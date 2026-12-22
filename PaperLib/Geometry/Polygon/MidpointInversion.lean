module

public import PaperLib.Geometry.Polygon.Quadrilateral
public import Mathlib.LinearAlgebra.AffineSpace.Combination

/-!
# Midpoint-Polygon Inversion, Alternating Multi-Area, and Even-Gon Parity Obstructions

Inversion of `Polygon.midpointPolygon` in affine torsors, the alternating multi-area invariant and
companion $2$-form identity for odd-sided polygons, and even-sided parity obstructions and fiber
signed-area invariance.

## Main declarations

* **Odd-$n$ inversion**: `Polygon.outscribedPolygon`, `Polygon.outscribedPolygon_apply_vsub`,
  `Polygon.outscribedPolygon_apply_vec`, `Polygon.outscribedPolygon_rotate`,
  `Polygon.outscribedPolygon_map`, `Polygon.outscribedPolygon_finRotate_two_vsub`,
  `Polygon.midpointPolygon_outscribedPolygon`, `Polygon.outscribedPolygon_midpointPolygon`,
  `Polygon.existsUnique_midpointPolygon_eq`, `Polygon.midpointPolygonEquiv`,
  `Polygon.sum_dist_outscribedPolygon_finRotate_two`.
* **Alternating multi-area**: `Polygon.alternatingShoelaceAt`,
  `Polygon.alternatingShoelaceAt_eq_alternatingShoelaceAt`, `Polygon.alternatingShoelace`,
  `Polygon.alternatingShoelace_eq_sum_chords`, `Polygon.alternatingShoelace_rotate`,
  `Polygon.alternatingShoelace_reverse`, `Polygon.shoelace_outscribedPolygon`,
  `Polygon.sum_bilinear_outscribed_sub_swap`, `Polygon.alternatingArea`,
  `Polygon.alternatingArea_three`, `Polygon.signedArea_outscribedPolygon`.
* **Even-$n$ obstruction & fibers**: `Polygon.alternatingVertexSum`,
  `Polygon.alternatingVertexSum_eq_sum_vsub`, `Polygon.alternatingVertexSum_eq_sum`,
  `Polygon.alternatingVertexSum_map_vadd`, `Polygon.alternatingVertexSum_rotate`,
  `Polygon.outscribedPolygonFrom`, `Polygon.exists_midpointPolygon_eq_iff`,
  `Polygon.midpointPolygon_eq_iff_vsub_eq`,
  `Polygon.existsUnique_midpointPolygon_eq_and_apply_zero`, `Polygon.outscribedFiberEquiv`,
  `Polygon.shoelace_eq_of_midpointPolygon_eq`, `Polygon.signedArea_eq_of_midpointPolygon_eq`.
* **Witnesses**: `Polygon.rightTrianglePolygon`, `Polygon.unitSquareOutscribed₁`,
  `Polygon.unitSquareOutscribed₂`, `Polygon.unitTrapezoidPolygon`.

## References

* Maxim Arnold, Lael Costa, Serge Tabachnikov, *A family of maps and a vector field on plane
  polygons*, arXiv:2402.15848 (2024) (source licensed under CC BY 4.0).
-/

public section

open Module
open scoped RealInnerProductSpace

namespace Polygon

/-! ### Private Combinatorial and Parity Helpers -/

private lemma iterate_finRotate_eq_pow {n : ℕ} (k : ℕ) (i : Fin n) :
    (finRotate n)^[k] i = (finRotate n ^ k) i := by
  induction k with | zero => rfl | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply, ih]

private lemma val_iterate_finRotate {n : ℕ} (k : ℕ) (i : Fin n) :
    (((finRotate n)^[k] i) : ℕ) = (i.val + k) % n := by
  rw [iterate_finRotate_eq_pow, Fin.coe_finRotate_pow]

private lemma val_iterate_finRotate_of_lt {n k : ℕ} {i : Fin n} (h : i.val + k < n) :
    (((finRotate n)^[k] i) : ℕ) = i.val + k := by rw [val_iterate_finRotate, Nat.mod_eq_of_lt h]

private lemma val_iterate_finRotate_of_ge {n k : ℕ} {i : Fin n} (h1 : n ≤ i.val + k) (h2 : k < n) :
    (((finRotate n)^[k] i) : ℕ) = i.val + k - n := by
  rw [val_iterate_finRotate, Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by have := i.isLt; omega)]

private lemma iterate_finRotate_self {n : ℕ} (i : Fin n) : (finRotate n)^[n] i = i := by
  ext; rw [val_iterate_finRotate, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private lemma iterate_finRotate_neg_iterate {n : ℕ} (k : ℕ) (i : Fin n) :
    (finRotate n)^[k] (-((finRotate n)^[k] i)) = -i := by
  induction k with | zero => rfl | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', Fin.finRotate_neg_finRotate, ih]

private lemma sum_neg_one_pow_of_even {R : Type*} [Ring R] {n : ℕ} (hn : Even n) :
    ∑ j : Fin n, (-1 : R) ^ j.val = 0 := by
  obtain ⟨m, rfl⟩ := hn; induction m with | zero => simp | succ m ih =>
    rw [show m + 1 + (m + 1) = (m + m + 1) + 1 by omega, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, (show Even (m + m) from ⟨m, rfl⟩).neg_one_pow,
      (show Odd (m + m + 1) from ⟨m, by omega⟩).neg_one_pow]; abel

private lemma sum_neg_one_pow_of_odd {R : Type*} [Ring R] {n : ℕ} (hn : Odd n) :
    ∑ j : Fin n, (-1 : R) ^ j.val = 1 := by
  obtain ⟨m, rfl⟩ := hn; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
  rw [sum_neg_one_pow_of_even (R := R) ⟨m, by omega⟩,
    (show Even (2 * m) from ⟨m, by omega⟩).neg_one_pow, zero_add]

private lemma neg_one_pow_sub_of_odd {R : Type*} [Ring R] {n k : ℕ} (hn : Odd n) (hk : k ≤ n) :
    (-1 : R) ^ (n - k) = -(-1 : R) ^ k := by
  have h1 : (-1 : R) ^ (n - k) * (-1 : R) ^ k = -1 := by
    rw [← pow_add, Nat.sub_add_cancel hk, hn.neg_one_pow]
  calc (-1 : R) ^ (n - k) = (-1 : R) ^ (n - k) * ((-1 : R) ^ k * (-1 : R) ^ k) := by
        rw [← pow_add, (show Even (k + k) from ⟨k, rfl⟩).neg_one_pow, mul_one]
    _ = ((-1 : R) ^ (n - k) * (-1 : R) ^ k) * (-1 : R) ^ k := (mul_assoc _ _ _).symm
    _ = -(-1 : R) ^ k := by rw [h1, neg_one_mul]

private lemma neg_one_pow_val_finRotate_of_even {R : Type*} [Ring R] {n : ℕ}
    (hn : Even n) (i : Fin n) : (-1 : R) ^ (finRotate n i).val = -(-1 : R) ^ i.val := by
  have : NeZero n := i.neZero; rw [finRotate_apply]; exact TauCeti.neg_one_pow_val_add_one hn i

private lemma sum_ite_eq_add {α R : Type*} [Fintype α] [AddCommMonoid R]
    (a : α) (p q : α → Prop) [DecidablePred p] [DecidablePred q] (f : α → R)
    (hp : p a) (hq : ¬q a) (hiff : ∀ x, x ≠ a → (p x ↔ q x)) :
    (∑ x, if p x then f x else 0) = (∑ x, if q x then f x else 0) + f a := by
  classical
  rw [show f a = ∑ x : α, if x = a then f x else 0 by simp, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases h : x = a <;> [subst h; skip] <;> simp [*]

private lemma sum_neg_one_pow_gt_sub_lt_of_odd {R : Type*} [Ring R] {n : ℕ} (hn : Odd n)
    (k : Fin n) :
    (∑ j : Fin n, if k < j then (-1 : R) ^ j.val else 0) -
      (∑ i : Fin n, if i < k then (-1 : R) ^ i.val else 0) = 0 := by
  obtain ⟨m, rfl⟩ := hn; induction k using Fin.induction with
  | zero =>
    rw [Fin.sum_univ_succ]; simp only [Fin.not_lt_zero, ite_false, Finset.sum_const_zero, sub_zero,
      Fin.succ_pos, ite_true, zero_add]
    have hsum := sum_neg_one_pow_of_odd (R := R) ⟨m, rfl⟩
    rw [Fin.sum_univ_succ] at hsum; simp only [Fin.val_zero, pow_zero] at hsum
    exact add_left_cancel (a := (1 : R)) (by rw [hsum, add_zero])
  | succ k ih =>
    have h1 := sum_ite_eq_add k.succ (k.castSucc < ·) (k.succ < ·) (fun j ↦ (-1 : R) ^ j.val)
      Fin.castSucc_lt_succ (lt_irrefl _) fun j hj ↦ by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
        have := Fin.val_ne_of_ne hj; simp only [Fin.val_succ] at this; omega
    have h2 := sum_ite_eq_add k.castSucc (· < k.succ) (· < k.castSucc) (fun i ↦ (-1 : R) ^ i.val)
      Fin.castSucc_lt_succ (lt_irrefl _) fun i hi ↦ by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
        have := Fin.val_ne_of_ne hi; simp only [Fin.val_castSucc] at this; omega
    rw [h1, Fin.val_succ, pow_succ, mul_neg_one] at ih; rw [h2, Fin.val_castSucc]
    calc _ = ((∑ j, if k.succ < j then (-1 : R) ^ j.val else 0) + -(-1 : R) ^ k.val -
          ∑ i, if i < k.castSucc then (-1 : R) ^ i.val else 0) := by abel
      _ = 0 := ih

private lemma alternating_sum_add_shift {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {n : ℕ} (hn : Odd n) (f : Fin n → V) (i : Fin n) :
    (∑ j : Fin n, (-1 : R) ^ j.val • f ((finRotate n)^[j.val] i)) +
      (∑ j : Fin n, (-1 : R) ^ j.val • f ((finRotate n)^[j.val + 1] i)) = (2 : R) • f i := by
  obtain ⟨m, rfl⟩ := hn
  rw [Fin.sum_univ_succ (n := 2 * m), Fin.sum_univ_castSucc (n := 2 * m)]
  simp only [Fin.val_zero, pow_zero, one_smul, Function.iterate_zero, id_eq, Fin.val_succ,
    Fin.val_castSucc, Fin.val_last, (show Even (2 * m) from ⟨m, by omega⟩).neg_one_pow,
    iterate_finRotate_self]
  rw [two_smul, add_assoc, ← add_assoc (∑ _ : Fin (2 * m), _),
    show (∑ k : Fin (2 * m), (-1 : R) ^ (k.val + 1) • f ((finRotate (2 * m + 1))^[k.val + 1] i)) +
      (∑ k : Fin (2 * m), (-1 : R) ^ k.val • f ((finRotate (2 * m + 1))^[k.val + 1] i)) = 0 by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [pow_succ, mul_neg_one, neg_smul, neg_add_cancel],
    zero_add]

/-! ### Section 1: Odd-$n$ Midpoint-Polygon Inversion -/

section OutscribedAffine

variable {R V V' P P' : Type*} {n : ℕ}
variable [Ring R] [AddCommGroup V] [Module R V] [AddTorsor V P]

variable (R) in
/-- Alternating-weight affine combination polygon with weights `(-1 : R) ^ j.val`; for odd `n`
and `[Invertible (2 : R)]`, the unique outscribed inverse of `Polygon.midpointPolygon R`. -/
noncomputable def outscribedPolygon (poly : Polygon P n) : Polygon P n :=
  ⟨fun i ↦ Finset.univ.affineCombination R
    (fun j : Fin n ↦ poly ((finRotate n)^[j.val] i)) (fun j ↦ (-1 : R) ^ j.val)⟩

variable (R) in
theorem outscribedPolygon_def (poly : Polygon P n) :
    poly.outscribedPolygon R = ⟨fun i ↦ Finset.univ.affineCombination R
      (fun j : Fin n ↦ poly ((finRotate n)^[j.val] i)) (fun j ↦ (-1 : R) ^ j.val)⟩ := by rfl

@[simp, grind =] theorem outscribedPolygon_apply (poly : Polygon P n) (i : Fin n) :
    poly.outscribedPolygon R i = Finset.univ.affineCombination R
      (fun j : Fin n ↦ poly ((finRotate n)^[j.val] i)) (fun j ↦ (-1 : R) ^ j.val) := by rfl

theorem outscribedPolygon_apply_vsub (hn : Odd n) (poly : Polygon P n) (p₀ : P) (i : Fin n) :
    poly.outscribedPolygon R i -ᵥ p₀ =
      ∑ j : Fin n, (-1 : R) ^ j.val • (poly ((finRotate n)^[j.val] i) -ᵥ p₀) :=
  (Finset.sum_smul_vsub_const_eq_affineCombination_vsub _ _ _ _ (sum_neg_one_pow_of_odd hn)).symm

theorem outscribedPolygon_apply_vec (hn : Odd n) (poly : Polygon V n) (i : Fin n) :
    poly.outscribedPolygon R i =
      ∑ j : Fin n, (-1 : R) ^ j.val • poly ((finRotate n)^[j.val] i) :=
  Finset.affineCombination_eq_linear_combination _ _ _ (sum_neg_one_pow_of_odd hn)

@[simp, grind =] theorem outscribedPolygon_rotate (poly : Polygon P n) :
    poly.rotate.outscribedPolygon R = (poly.outscribedPolygon R).rotate := by
  ext i; simp only [outscribedPolygon_apply, rotate_apply]
  refine Finset.affineCombination_congr _ (fun _ _ ↦ rfl) (fun j _ ↦ ?_)
  rw [← Function.iterate_succ_apply' (finRotate n) j.val i, Function.iterate_succ_apply]

theorem outscribedPolygon_map [AddCommGroup V'] [Module R V'] [AddTorsor V' P']
    (hn : Odd n) (f : P →ᵃ[R] P') (poly : Polygon P n) :
    (poly.map f).outscribedPolygon R = (poly.outscribedPolygon R).map f := by
  ext i; rw [outscribedPolygon_apply, map_apply, outscribedPolygon_apply,
    Finset.map_affineCombination _ _ _ (sum_neg_one_pow_of_odd hn)]
  exact Finset.affineCombination_congr _ (fun _ _ ↦ rfl) (fun _ _ ↦ map_apply f poly _)

/-- Adjacent outscribed-vertex sum identity for odd `n` relative to any basepoint `p₀`. -/
theorem outscribedPolygon_vsub_add_finRotate (hn : Odd n) (poly : Polygon P n) (p₀ : P)
    (i : Fin n) :
    (poly.outscribedPolygon R i -ᵥ p₀) + (poly.outscribedPolygon R (finRotate n i) -ᵥ p₀) =
      (2 : R) • (poly i -ᵥ p₀) := by
  rw [poly.outscribedPolygon_apply_vsub hn p₀ i,
    poly.outscribedPolygon_apply_vsub hn p₀ (finRotate n i)]
  simp_rw [← Function.iterate_succ_apply (finRotate n) _ i]
  exact alternating_sum_add_shift hn (fun k ↦ poly k -ᵥ p₀) i

/-- **Two-step diagonal identity**: for odd `n` over any ring `R`,
`S (finRotate n (finRotate n i)) -ᵥ S i = (2 : R) • poly.edgeVec i`. -/
theorem outscribedPolygon_finRotate_two_vsub (hn : Odd n) (poly : Polygon P n) (i : Fin n) :
    poly.outscribedPolygon R (finRotate n (finRotate n i)) -ᵥ poly.outscribedPolygon R i =
      (2 : R) • poly.edgeVec i := by
  have h1 := poly.outscribedPolygon_vsub_add_finRotate (R := R) hn (poly i) i
  have h2 := poly.outscribedPolygon_vsub_add_finRotate (R := R) hn (poly i) (finRotate n i)
  rw [vsub_self, smul_zero] at h1; rw [← vsub_sub_vsub_cancel_right _ _ (poly i), edgeVec_def]
  calc _ = ((poly.outscribedPolygon R (finRotate n i) -ᵥ poly i) +
          (poly.outscribedPolygon R (finRotate n (finRotate n i)) -ᵥ poly i)) -
        ((poly.outscribedPolygon R i -ᵥ poly i) +
          (poly.outscribedPolygon R (finRotate n i) -ᵥ poly i)) := by abel
    _ = (2 : R) • (poly (finRotate n i) -ᵥ poly i) := by rw [h1, h2, sub_zero]

variable [Invertible (2 : R)]

/-- **Right inverse of `Polygon.midpointPolygon` for odd `n`**. -/
theorem midpointPolygon_outscribedPolygon (hn : Odd n) (poly : Polygon P n) :
    (poly.outscribedPolygon R).midpointPolygon R = poly := by
  ext i; apply vsub_left_cancel (p := poly i)
  rw [midpointPolygon_apply, midpoint_vsub, ← smul_add,
    poly.outscribedPolygon_vsub_add_finRotate hn (poly i) i, vsub_self, smul_zero, smul_zero]

/-- **Left inverse of `Polygon.midpointPolygon` for odd `n`**. -/
theorem outscribedPolygon_midpointPolygon (hn : Odd n) (poly : Polygon P n) :
    (poly.midpointPolygon R).outscribedPolygon R = poly := by
  ext i; apply vsub_left_cancel (p := poly i)
  rw [(poly.midpointPolygon R).outscribedPolygon_apply_vsub hn (poly i) i, vsub_self]
  simp only [midpointPolygon_apply, midpoint_vsub]
  simp_rw [← Function.iterate_succ_apply' (finRotate n) _ i, smul_add, Finset.sum_add_distrib,
    show ∀ (j : Fin n) (x : V), (-1 : R) ^ j.val • (⅟(2 : R)) • x =
      (⅟(2 : R)) • ((-1 : R) ^ j.val • x) from fun j x ↦ by
      rw [smul_smul, smul_smul, Commute.pow_left (Commute.neg_left (Commute.one_left _)) j.val],
    ← Finset.smul_sum, ← smul_add, alternating_sum_add_shift hn (fun k ↦ poly k -ᵥ poly i) i,
    vsub_self, smul_zero]

/-- **Unique odd-gon midpoint inversion** for odd `n` and `[Invertible (2 : R)]`. -/
theorem existsUnique_midpointPolygon_eq (hn : Odd n) (poly : Polygon P n) :
    ∃! S : Polygon P n, S.midpointPolygon R = poly :=
  ⟨poly.outscribedPolygon R, poly.midpointPolygon_outscribedPolygon hn,
    fun S hS ↦ by rw [← hS, S.outscribedPolygon_midpointPolygon hn]⟩

variable (R P) in
/-- Bijection `Polygon P n ≃ Polygon P n` given by `midpointPolygon R` and `outscribedPolygon R`
for odd `n` and `[Invertible (2 : R)]`. -/
noncomputable def midpointPolygonEquiv (hn : Odd n) : Polygon P n ≃ Polygon P n where
  toFun := midpointPolygon R; invFun := outscribedPolygon R
  left_inv := outscribedPolygon_midpointPolygon hn
  right_inv := midpointPolygon_outscribedPolygon hn

@[simp, grind =] theorem midpointPolygonEquiv_apply (hn : Odd n) (poly : Polygon P n) :
    midpointPolygonEquiv R P hn poly = poly.midpointPolygon R := by rfl

@[simp, grind =] theorem midpointPolygonEquiv_symm_apply (hn : Odd n) (poly : Polygon P n) :
    (midpointPolygonEquiv R P hn).symm poly = poly.outscribedPolygon R := by rfl
end OutscribedAffine

section OutscribedMetric
variable {V P : Type*} {n : ℕ}
variable [SeminormedAddCommGroup V] [NormedSpace ℝ V] [PseudoMetricSpace P] [NormedAddTorsor V P]
theorem dist_outscribedPolygon_finRotate_two (hn : Odd n) (poly : Polygon P n) (i : Fin n) :
    dist (poly.outscribedPolygon ℝ (finRotate n (finRotate n i))) (poly.outscribedPolygon ℝ i) =
      2 * poly.edgeLength i := by
  rw [dist_eq_norm_vsub V, poly.outscribedPolygon_finRotate_two_vsub hn i, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), edgeLength_eq_norm_edgeVec]

/-- For odd `n`, the sum of two-step diagonal lengths of `poly.outscribedPolygon ℝ` equals
`2 * poly.perimeter`. -/
theorem sum_dist_outscribedPolygon_finRotate_two (hn : Odd n) (poly : Polygon P n) :
    ∑ i : Fin n, dist (poly.outscribedPolygon ℝ (finRotate n (finRotate n i)))
        (poly.outscribedPolygon ℝ i) = 2 * poly.perimeter := by
  simp_rw [poly.dist_outscribedPolygon_finRotate_two hn, ← Finset.mul_sum, perimeter_def]
end OutscribedMetric

/-! ### Section 2: Alternating Multi-Area and Outscribed Shoelace/Form Identities -/

section AlternatingShoelace

variable {R V M P : Type*} {n : ℕ}
variable [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M] [AddTorsor V P]

/-- Anchored alternating multi-area sum
$\sum_{0 \le i < j < n} (-1)^{i+j} \omega(p_i -_{\mathrm{v}} p_0, p_j -_{\mathrm{v}} p_0)$. -/
def alternatingShoelaceAt (ω : V →ₗ[R] V →ₗ[R] M) (p₀ : P) (poly : Polygon P n) : M :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i < j then (-1 : R) ^ (i.val + j.val) • ω (poly i -ᵥ p₀) (poly j -ᵥ p₀) else 0

theorem alternatingShoelaceAt_def (ω : V →ₗ[R] V →ₗ[R] M) (p₀ : P) (poly : Polygon P n) :
    poly.alternatingShoelaceAt ω p₀ = ∑ i : Fin n, ∑ j : Fin n,
      if i < j then (-1 : R) ^ (i.val + j.val) • ω (poly i -ᵥ p₀) (poly j -ᵥ p₀) else 0 := by rfl

/-- **Basepoint independence of `alternatingShoelaceAt`** for odd `n` and alternating `ω`. -/
theorem alternatingShoelaceAt_eq_alternatingShoelaceAt (hn : Odd n)
    {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0) (p₀ q₀ : P) (poly : Polygon P n) :
    poly.alternatingShoelaceAt ω p₀ = poly.alternatingShoelaceAt ω q₀ := by
  set d : V := q₀ -ᵥ p₀
  have hshift : ∀ x : P, x -ᵥ p₀ = (x -ᵥ q₀) + d := fun x ↦ (vsub_add_vsub_cancel x q₀ p₀).symm
  rw [alternatingShoelaceAt_def, alternatingShoelaceAt_def]
  simp_rw [show ∀ i j : Fin n,
      (if i < j then (-1 : R) ^ (i.val + j.val) • ω (poly i -ᵥ p₀) (poly j -ᵥ p₀) else 0) =
      (if i < j then (-1 : R) ^ (i.val + j.val) • ω (poly i -ᵥ q₀) (poly j -ᵥ q₀) else 0) +
      ((if i < j then (-1 : R) ^ (i.val + j.val) • ω (poly i -ᵥ q₀) d else 0) -
       (if i < j then (-1 : R) ^ (i.val + j.val) • ω (poly j -ᵥ q₀) d else 0)) from fun i j ↦ by
      split_ifs
      · rw [hshift (poly i), hshift (poly j)]
        simp only [map_add, LinearMap.add_apply, hω d, add_zero, smul_add]
        rw [← LinearMap.IsAlt.neg hω (poly j -ᵥ q₀) d, smul_neg]; abel
      · simp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  suffices hzero : (∑ i : Fin n, ∑ j : Fin n,
      if i < j then (-1 : R) ^ (i.val + j.val) • ω (poly i -ᵥ q₀) d else 0) -
    (∑ i : Fin n, ∑ j : Fin n,
      if i < j then (-1 : R) ^ (i.val + j.val) • ω (poly j -ᵥ q₀) d else 0) = 0 by
    rw [hzero, add_zero]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
    (f := fun i j ↦ if i < j then (-1 : R) ^ (i.val + j.val) • ω (poly j -ᵥ q₀) d else 0),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hfac : ∀ (p : Fin n → Prop) [DecidablePred p],
      (∑ j : Fin n, if p j then (-1 : R) ^ (k.val + j.val) • ω (poly k -ᵥ q₀) d else 0) =
        ((-1 : R) ^ k.val * ∑ j : Fin n, if p j then (-1 : R) ^ j.val else 0) •
          ω (poly k -ᵥ q₀) d := fun p _ ↦ by
    rw [Finset.mul_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [pow_add]
  simp_rw [Nat.add_comm (_ : ℕ) k.val, hfac, ← sub_smul, ← mul_sub,
    sum_neg_one_pow_gt_sub_lt_of_odd hn k, mul_zero, zero_smul]

/-- Basepoint-free alternating multi-area shoelace sum of `poly : Polygon P n`. -/
noncomputable def alternatingShoelace (ω : V →ₗ[R] V →ₗ[R] M) (poly : Polygon P n) : M :=
  poly.alternatingShoelaceAt ω (Classical.arbitrary P)

theorem alternatingShoelace_def (ω : V →ₗ[R] V →ₗ[R] M) (poly : Polygon P n) :
    poly.alternatingShoelace ω = poly.alternatingShoelaceAt ω (Classical.arbitrary P) := by rfl

theorem alternatingShoelace_eq_alternatingShoelaceAt (hn : Odd n) {ω : V →ₗ[R] V →ₗ[R] M}
    (hω : ∀ v, ω v v = 0) (p₀ : P) (poly : Polygon P n) :
    poly.alternatingShoelace ω = poly.alternatingShoelaceAt ω p₀ :=
  alternatingShoelaceAt_eq_alternatingShoelaceAt hn hω (Classical.arbitrary P) p₀ poly

/-- **Chord-sum identity**: for odd `n`, alternating `ω`, and any basepoint `p₀`,
`poly.alternatingShoelace ω` decomposes over chord step sizes `1 ≤ k ≤ n / 2`. -/
theorem alternatingShoelace_eq_sum_chords (hn : Odd n) {ω : V →ₗ[R] V →ₗ[R] M}
    (hω : ∀ v, ω v v = 0) (p₀ : P) (poly : Polygon P n) :
    poly.alternatingShoelace ω =
      ∑ k ∈ Finset.Icc 1 (n / 2), (-1 : R) ^ k •
        ∑ i : Fin n, ω (poly i -ᵥ p₀) (poly ((finRotate n)^[k] i) -ᵥ p₀) := by
  have hn_eq : n = 2 * (n / 2) + 1 := by obtain ⟨m, rfl⟩ := hn; omega
  rw [poly.alternatingShoelace_eq_alternatingShoelaceAt hn hω p₀, alternatingShoelaceAt_def,
    ← Finset.sum_product' (s := Finset.univ) (t := Finset.univ), ← Finset.sum_filter]
  simp_rw [Finset.smul_sum]; rw [← Finset.sum_product']; symm
  refine Finset.sum_nbij'
    (fun p : ℕ × Fin n ↦ if p.2.val + p.1 < n
      then (p.2, (finRotate n)^[p.1] p.2) else ((finRotate n)^[p.1] p.2, p.2))
    (fun q : Fin n × Fin n ↦ if q.2.val - q.1.val ≤ n / 2
      then (q.2.val - q.1.val, q.1) else (n - (q.2.val - q.1.val), q.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, i⟩ hp; obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
    have hi := i.isLt; dsimp only
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and]
    split_ifs with hw
    · change i.val < ((finRotate n)^[k] i).val; rw [val_iterate_finRotate_of_lt hw]; omega
    · change ((finRotate n)^[k] i).val < i.val
      rw [val_iterate_finRotate_of_ge (by omega) (by omega)]; omega
  · rintro ⟨a, b⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and,
      Fin.lt_def] at hq
    have hb := b.isLt; dsimp only
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]; split_ifs <;> omega
  · rintro ⟨k, i⟩ hp; obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
    have hi := i.isLt; dsimp only; split_ifs with hw hle hle'
    · rw [val_iterate_finRotate_of_lt hw]; simp [show i.val + k - i.val = k by omega]
    · exact absurd (by dsimp; rw [val_iterate_finRotate_of_lt hw]; omega) hle
    · dsimp at hle'; rw [val_iterate_finRotate_of_ge (by omega) (by omega)] at hle'; omega
    · rw [val_iterate_finRotate_of_ge (by omega) (by omega)]
      simp [show n - (i.val - (i.val + k - n)) = k by omega]
  · rintro ⟨a, b⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and,
      Fin.lt_def] at hq
    have hb := b.isLt; dsimp only; split_ifs with hle hw hw'
    · simp [show (finRotate n)^[b.val - a.val] a = b by
        ext; rw [val_iterate_finRotate_of_lt (by omega)]; omega]
    · exact absurd (by dsimp; omega) hw
    · dsimp at hw'; omega
    · simp [show (finRotate n)^[n - (b.val - a.val)] b = a by
        ext; rw [val_iterate_finRotate_of_ge (by omega) (by omega)]; omega]
  · rintro ⟨k, i⟩ hp; obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hp).1
    have hi := i.isLt; dsimp only; split_ifs with hw
    · rw [val_iterate_finRotate_of_lt hw, show i.val + (i.val + k) = 2 * i.val + k by omega,
        pow_add, (show Even (2 * i.val) from ⟨i.val, by omega⟩).neg_one_pow, one_mul]
    · have h1 : (-1 : R) ^ (((finRotate n)^[k] i).val + i.val + n) = (-1 : R) ^ k := by
        rw [val_iterate_finRotate_of_ge (by omega) (by omega),
          show i.val + k - n + i.val + n = 2 * i.val + k by omega, pow_add,
          (show Even (2 * i.val) from ⟨i.val, by omega⟩).neg_one_pow, one_mul]
      rw [pow_add, hn.neg_one_pow, mul_neg_one] at h1; dsimp only
      rw [neg_eq_iff_eq_neg.mp h1,
        ← LinearMap.IsAlt.neg hω (poly i -ᵥ p₀) (poly ((finRotate n)^[k] i) -ᵥ p₀),
        neg_smul, smul_neg, neg_neg]

/-- For odd `n` and alternating `ω`, cyclic relabelling preserves `Polygon.alternatingShoelace`. -/
theorem alternatingShoelace_rotate (hn : Odd n) {ω : V →ₗ[R] V →ₗ[R] M}
    (hω : ∀ v, ω v v = 0) (poly : Polygon P n) :
    poly.rotate.alternatingShoelace ω = poly.alternatingShoelace ω := by
  let p₀ : P := Classical.arbitrary P
  rw [poly.rotate.alternatingShoelace_eq_sum_chords hn hω p₀,
    poly.alternatingShoelace_eq_sum_chords hn hω p₀]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_
  simp_rw [show ∀ i : Fin n, poly.rotate ((finRotate n)^[k] i) =
      poly ((finRotate n)^[k] (finRotate n i)) from fun i ↦ by
      rw [rotate_apply, ← Function.iterate_succ_apply' (finRotate n) k i,
        Function.iterate_succ_apply], rotate_apply]
  exact Equiv.sum_comp (finRotate n) (fun j ↦ ω (poly j -ᵥ p₀) (poly ((finRotate n)^[k] j) -ᵥ p₀))

/-- For odd `n` and alternating `ω`, orientation reversal negates `Polygon.alternatingShoelace`. -/
theorem alternatingShoelace_reverse (hn : Odd n) {ω : V →ₗ[R] V →ₗ[R] M}
    (hω : ∀ v, ω v v = 0) (poly : Polygon P n) :
    poly.reverse.alternatingShoelace ω = -poly.alternatingShoelace ω := by
  let p₀ : P := Classical.arbitrary P
  rw [poly.reverse.alternatingShoelace_eq_sum_chords hn hω p₀,
    poly.alternatingShoelace_eq_sum_chords hn hω p₀, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← smul_neg]; congr 1; rw [← Finset.sum_neg_distrib]
  let e : Fin n ≃ Fin n := ((finRotate n) ^ k).trans (Equiv.neg (Fin n))
  rw [← Equiv.sum_comp e (fun j ↦ -ω (poly j -ᵥ p₀) (poly ((finRotate n)^[k] j) -ᵥ p₀))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [reverse_apply, reverse_apply,
    show e i = -((finRotate n)^[k] i) from congrArg Neg.neg (iterate_finRotate_eq_pow k i).symm,
    iterate_finRotate_neg_iterate]
  exact (LinearMap.IsAlt.neg hω _ _).symm

theorem alternatingShoelace_three {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0)
    (poly : Polygon P 3) : poly.alternatingShoelace ω = -poly.shoelace ω := by
  rw [poly.alternatingShoelace_eq_sum_chords ⟨1, rfl⟩ hω (poly 0),
    poly.shoelace_eq_shoelaceAt hω (poly 0), shoelaceAt_def]; simp [Finset.Icc_self]

/-- **Outscribed shoelace identity**: for odd `n` and alternating `ω` over any commutative ring `R`,
`(poly.outscribedPolygon R).shoelace ω = -(4 : R) • poly.alternatingShoelace ω`. -/
theorem shoelace_outscribedPolygon (hn : Odd n) {ω : V →ₗ[R] V →ₗ[R] M}
    (hω : ∀ v, ω v v = 0) (poly : Polygon P n) :
    (poly.outscribedPolygon R).shoelace ω = -(4 : R) • poly.alternatingShoelace ω := by
  obtain ⟨m, rfl⟩ := hn; let p₀ : P := Classical.arbitrary P
  set v : Fin (2 * m + 1) → V := fun i ↦ poly i -ᵥ p₀
  set s : Fin (2 * m + 1) → V := fun i ↦ poly.outscribedPolygon R i -ᵥ p₀
  set c : ℕ → M := fun k ↦ ∑ i : Fin (2 * m + 1), ω (v i) (v ((finRotate (2 * m + 1))^[k] i))
  rw [(poly.outscribedPolygon R).shoelace_eq_shoelaceAt hω p₀, shoelaceAt_def]
  change ∑ i : Fin (2 * m + 1), ω (s i) (s (finRotate (2 * m + 1) i)) = _
  simp_rw [show ∀ i, ω (s i) (s (finRotate (2 * m + 1) i)) = (2 : R) • ω (s i) (v i) from
    fun i ↦ by
      have hs : s (finRotate (2 * m + 1) i) = (2 : R) • v i - s i :=
        eq_sub_of_add_eq' (poly.outscribedPolygon_vsub_add_finRotate ⟨m, rfl⟩ p₀ i)
      rw [hs, map_sub, map_smul, hω (s i), sub_zero], ← Finset.smul_sum]
  rw [show (∑ i, ω (s i) (v i)) = ∑ j : Fin (2 * m + 1), (-1 : R) ^ j.val •
        ∑ i, ω (v ((finRotate (2 * m + 1))^[j.val] i)) (v i) by
      simp_rw [show ∀ i, s i = ∑ j : Fin (2 * m + 1), (-1 : R) ^ j.val •
          v ((finRotate (2 * m + 1))^[j.val] i) from
        fun i ↦ poly.outscribedPolygon_apply_vsub ⟨m, rfl⟩ p₀ i,
        map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.smul_sum).symm,
    Fin.sum_univ_succ,
    show (-1 : R) ^ (0 : Fin (2 * m + 1)).val •
      ∑ i, ω (v ((finRotate (2 * m + 1))^[(0 : Fin (2 * m + 1)).val] i)) (v i) = 0 by simp [hω],
    zero_add]
  have hIcc : poly.alternatingShoelace ω = ∑ r : Fin m, (-1 : R) ^ (r.val + 1) • c (r.val + 1) := by
    rw [poly.alternatingShoelace_eq_sum_chords ⟨m, rfl⟩ hω p₀, show (2 * m + 1) / 2 = m by omega]
    exact Finset.sum_bij (fun k hk ↦ ⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂
        have hv := congrArg Fin.val h; dsimp at hv; omega)
      (fun r _ ↦ ⟨r.val + 1, Finset.mem_Icc.mpr ⟨by omega, r.isLt⟩, by ext; simp⟩)
      (fun k hk ↦ by have := Finset.mem_Icc.mp hk; simp [show k - 1 + 1 = k by omega]; rfl)
  let e : Fin (m + m) ≃ Fin (2 * m) := finCongr (by omega)
  rw [← Equiv.sum_comp e, Fin.sum_univ_add,
    show (∑ r : Fin m, (-1 : R) ^ (e (Fin.castAdd m r)).succ.val •
        ∑ i, ω (v ((finRotate (2 * m + 1))^[(e (Fin.castAdd m r)).succ.val] i)) (v i)) =
        -poly.alternatingShoelace ω by
      rw [hIcc, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show (e (Fin.castAdd m r)).succ.val = r.val + 1 from rfl, ← smul_neg,
        ← Finset.sum_neg_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ (LinearMap.IsAlt.neg hω _ _).symm),
    show (∑ r : Fin m, (-1 : R) ^ (e (Fin.natAdd m r)).succ.val •
        ∑ i, ω (v ((finRotate (2 * m + 1))^[(e (Fin.natAdd m r)).succ.val] i)) (v i)) =
        -poly.alternatingShoelace ω by
      rw [hIcc, ← Finset.sum_neg_distrib, ← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; have hr := r.isLt
      rw [show (e (Fin.natAdd m (Fin.revPerm r))).succ.val = (2 * m + 1) - (r.val + 1) by
          change m + (m - (r.val + 1)) + 1 = _; omega,
        neg_one_pow_sub_of_odd ⟨m, rfl⟩ (by omega),
        show (∑ i, ω (v ((finRotate (2 * m + 1))^[2 * m + 1 - (r.val + 1)] i)) (v i)) =
          c (r.val + 1) by
          rw [← Equiv.sum_comp ((finRotate (2 * m + 1)) ^ (r.val + 1))]
          exact Finset.sum_congr rfl fun q _ ↦ by
            rw [← iterate_finRotate_eq_pow, ← Function.iterate_add_apply,
              Nat.sub_add_cancel (by omega), iterate_finRotate_self], neg_smul],
    ← neg_add, smul_neg, ← two_smul R, smul_smul, show (2 : R) * 2 = 4 by norm_num, neg_smul]

/-- **Companion alternating $2$-form identity**: for odd `n`, any bilinear map
`B : V →ₗ[R] V →ₗ[R] M` over a commutative ring `R`, and any `u w : Fin n → V`. -/
theorem sum_bilinear_outscribed_sub_swap (hn : Odd n) (B : V →ₗ[R] V →ₗ[R] M) (u w : Fin n → V) :
    (∑ i : Fin n,
      (B (∑ j : Fin n, (-1 : R) ^ j.val • u ((finRotate n)^[j.val] i))
         (∑ j : Fin n, (-1 : R) ^ j.val • w ((finRotate n)^[j.val] (finRotate n i))) -
       B (∑ j : Fin n, (-1 : R) ^ j.val • u ((finRotate n)^[j.val] (finRotate n i)))
         (∑ j : Fin n, (-1 : R) ^ j.val • w ((finRotate n)^[j.val] i)))) =
    (4 : R) • ∑ i : Fin n, ∑ j : Fin n,
      if i < j then (-1 : R) ^ (i.val + j.val - 1) • (B (u i) (w j) - B (u j) (w i)) else 0 := by
  let Ω : (V × V) →ₗ[R] (V × V) →ₗ[R] M :=
    LinearMap.mk₂ R (fun x y : V × V ↦ B x.1 y.2 - B y.1 x.2)
      (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
      (fun _ _ _ ↦ by simp [smul_sub])
      (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; abel)
      (fun _ _ _ ↦ by simp [smul_sub])
  have hΩ : ∀ x : V × V, Ω x x = 0 := fun x ↦ sub_self (B x.1 x.2)
  let poly : Polygon (V × V) n := ⟨fun i ↦ (u i, w i)⟩
  have hmain := poly.shoelace_outscribedPolygon hn hΩ
  rw [(poly.outscribedPolygon R).shoelace_eq_shoelaceAt hΩ (0 : V × V), shoelaceAt_def,
    poly.alternatingShoelace_eq_alternatingShoelaceAt hn hΩ (0 : V × V),
    alternatingShoelaceAt_def] at hmain
  simp only [vsub_eq_sub, sub_zero, show ∀ i : Fin n, poly.outscribedPolygon R i =
      (∑ j : Fin n, (-1 : R) ^ j.val • u ((finRotate n)^[j.val] i),
       ∑ j : Fin n, (-1 : R) ^ j.val • w ((finRotate n)^[j.val] i)) from fun i ↦ by
      rw [poly.outscribedPolygon_apply_vec hn i]
      exact Prod.ext (by simp only [Prod.fst_sum, Prod.smul_fst]; rfl)
        (by simp only [Prod.snd_sum, Prod.smul_snd]; rfl), LinearMap.mk₂_apply, Ω] at hmain
  rw [hmain, neg_smul, ← smul_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs with hlt
  · have hpos : 1 ≤ i.val + j.val := by rw [Fin.lt_def] at hlt; omega
    rw [← neg_smul, show -(-1 : R) ^ (i.val + j.val) = (-1 : R) ^ (i.val + j.val - 1) by
      conv_lhs => rw [show i.val + j.val = (i.val + j.val - 1) + 1 by omega]
      rw [pow_succ, mul_neg_one, neg_neg]]
  · simp

end AlternatingShoelace

section AlternatingArea

variable {E P : Type*} {n : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] [AddTorsor E P]

/-- Planar alternating multi-area `poly.alternatingShoelace o.areaForm` of `poly : Polygon P n`. -/
noncomputable def alternatingArea (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) : ℝ :=
  poly.alternatingShoelace o.areaForm

theorem alternatingArea_def (o : Orientation ℝ E (Fin 2)) (poly : Polygon P n) :
    poly.alternatingArea o = poly.alternatingShoelace o.areaForm := by rfl

theorem alternatingArea_three (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 3) :
    poly.alternatingArea o = -2 * poly.signedArea o := by
  rw [alternatingArea_def, poly.alternatingShoelace_three o.areaForm_apply_self, signedArea_def]
  ring

/-- **Outscribed signed-area identity**: for odd `n`,
`(poly.outscribedPolygon ℝ).signedArea o = -2 * poly.alternatingArea o`. -/
theorem signedArea_outscribedPolygon (hn : Odd n) (o : Orientation ℝ E (Fin 2))
    (poly : Polygon P n) :
    (poly.outscribedPolygon ℝ).signedArea o = -2 * poly.alternatingArea o := by
  rw [signedArea_def, poly.shoelace_outscribedPolygon hn o.areaForm_apply_self,
    alternatingArea_def, smul_eq_mul]; ring

/-- For triangles (`n = 3`), the outscribed polygon has four times the signed area of `poly`. -/
theorem signedArea_outscribedPolygon_three (o : Orientation ℝ E (Fin 2)) (poly : Polygon P 3) :
    (poly.outscribedPolygon ℝ).signedArea o = 4 * poly.signedArea o := by
  rw [poly.signedArea_outscribedPolygon ⟨1, rfl⟩ o, poly.alternatingArea_three o]; ring

end AlternatingArea

/-! ### Section 3: Even-$n$ Alternating Vertex Sum and Parity Obstructions -/

section AlternatingVertexSum
variable {R V V' P P' : Type*} {n : ℕ} [AddCommGroup V] [AddTorsor V P]

/-- Alternating vertex sum $\sum_{i=0}^{n-1} (-1)^i (p_i -_{\mathrm{v}} p_0) \in V$ (`0` when
`n = 0`); basepoint-independent for even `n` and the exact obstruction to midpoint inversion. -/
def alternatingVertexSum (poly : Polygon P n) : V :=
  if h : 0 < n then ∑ i : Fin n, (-1 : ℤ) ^ i.val • (poly i -ᵥ poly ⟨0, h⟩) else 0

theorem alternatingVertexSum_def (poly : Polygon P n) :
    poly.alternatingVertexSum =
      if h : 0 < n then ∑ i : Fin n, (-1 : ℤ) ^ i.val • (poly i -ᵥ poly ⟨0, h⟩) else 0 := by rfl

@[simp, grind =] theorem alternatingVertexSum_zero (poly : Polygon P 0) :
    poly.alternatingVertexSum = 0 := by simp [alternatingVertexSum]

/-- **Basepoint independence for even `n`** of `Polygon.alternatingVertexSum`. -/
theorem alternatingVertexSum_eq_sum_vsub (hn : Even n) (p₀ : P) (poly : Polygon P n) :
    poly.alternatingVertexSum = ∑ i : Fin n, (-1 : ℤ) ^ i.val • (poly i -ᵥ p₀) := by
  by_cases h0 : 0 < n
  · rw [alternatingVertexSum_def, dite_eq_left h0]
    simp_rw [show ∀ i : Fin n, poly i -ᵥ poly ⟨0, h0⟩ = (poly i -ᵥ p₀) - (poly ⟨0, h0⟩ -ᵥ p₀) from
      fun i ↦ (vsub_sub_vsub_cancel_right _ _ p₀).symm, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, sum_neg_one_pow_of_even (R := ℤ) hn, zero_smul, sub_zero]
  · obtain rfl : n = 0 := by omega
    simp

/-- On a vector space `V` with even `n`, `Polygon.alternatingVertexSum` is the plain alternating
vertex sum $\sum_{i=0}^{n-1} (-1)^i p_i$. -/
theorem alternatingVertexSum_eq_sum (hn : Even n) (poly : Polygon V n) :
    poly.alternatingVertexSum = ∑ i : Fin n, (-1 : ℤ) ^ i.val • poly i := by
  simpa using poly.alternatingVertexSum_eq_sum_vsub hn (0 : V)

@[simp, grind =] theorem alternatingVertexSum_map_vadd (v : V) (poly : Polygon P n) :
    (poly.map (fun x ↦ v +ᵥ x)).alternatingVertexSum = poly.alternatingVertexSum := by
  rw [alternatingVertexSum_def, alternatingVertexSum_def]; split_ifs with h0
  · exact Finset.sum_congr rfl fun _ _ ↦ by simp [vadd_vsub_vadd_cancel_left]
  · rfl

@[simp, grind =] theorem alternatingVertexSum_map_affineMap [Ring R] [Module R V]
    [AddCommGroup V'] [Module R V'] [AddTorsor V' P'] (f : P →ᵃ[R] P') (poly : Polygon P n) :
    (poly.map f).alternatingVertexSum = f.linear poly.alternatingVertexSum := by
  rw [alternatingVertexSum_def, alternatingVertexSum_def]; split_ifs with h0
  · rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [map_apply, map_apply, ← AffineMap.linear_apply_vsub, map_zsmul]
  · simp

/-- For even `n`, cyclic relabelling negates `Polygon.alternatingVertexSum`. -/
theorem alternatingVertexSum_rotate (hn : Even n) (poly : Polygon P n) :
    poly.rotate.alternatingVertexSum = -poly.alternatingVertexSum := by
  let p₀ : P := Classical.arbitrary P
  rw [poly.rotate.alternatingVertexSum_eq_sum_vsub hn p₀,
    poly.alternatingVertexSum_eq_sum_vsub hn p₀, ← Finset.sum_neg_distrib,
    ← Equiv.sum_comp (finRotate n) (fun j ↦ -((-1 : ℤ) ^ j.val • (poly j -ᵥ p₀)))]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [rotate_apply, neg_one_pow_val_finRotate_of_even hn i, neg_smul, neg_neg]

theorem alternatingVertexSum_four (poly : Polygon P 4) :
    poly.alternatingVertexSum = (poly 2 -ᵥ poly 1) - (poly 3 -ᵥ poly 0) := by
  rw [poly.alternatingVertexSum_eq_sum_vsub ⟨2, rfl⟩ (poly 0), Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    show (-1 : ℤ) ^ (2 : Fin 4).val = 1 by decide,
    show (-1 : ℤ) ^ (3 : Fin 4).val = -1 by decide,
    one_zsmul, neg_one_zsmul, vsub_self, zero_add]
  rw [← vsub_sub_vsub_cancel_right (poly 2) (poly 1) (poly 0)]; abel

theorem alternatingVertexSum_four_eq_zero_iff (poly : Polygon P 4) :
    poly.alternatingVertexSum = 0 ↔ poly 1 -ᵥ poly 0 = poly 2 -ᵥ poly 3 := by
  rw [alternatingVertexSum_four, sub_eq_zero,
    ← vsub_sub_vsub_cancel_right (poly 2) (poly 1) (poly 0),
    ← vsub_sub_vsub_cancel_right (poly 2) (poly 3) (poly 0),
    sub_eq_iff_eq_add, eq_sub_iff_add_eq, eq_comm, add_comm]
end AlternatingVertexSum

section EvenMidpointInversion
variable {R V P : Type*} {n : ℕ} [Ring R] [AddCommGroup V] [Module R V] [AddTorsor V P]

variable (R) in
/-- Candidate outscribed polygon anchored at `s₀ : P`: vertex `k` is displaced from `s₀` by
`(-1)^(k+1) • (2 : R) • ∑_{j < k} (-1)^j • (poly j -ᵥ s₀)`. -/
def outscribedPolygonFrom (poly : Polygon P n) (s₀ : P) : Polygon P n :=
  ⟨fun k ↦ ((-1 : ℤ) ^ (k.val + 1) •
    ((2 : R) • ∑ j ∈ Finset.Iio k, (-1 : ℤ) ^ j.val • (poly j -ᵥ s₀))) +ᵥ s₀⟩

variable (R) in
theorem outscribedPolygonFrom_def (poly : Polygon P n) (s₀ : P) :
    poly.outscribedPolygonFrom R s₀ = ⟨fun k ↦ ((-1 : ℤ) ^ (k.val + 1) •
      ((2 : R) • ∑ j ∈ Finset.Iio k, (-1 : ℤ) ^ j.val • (poly j -ᵥ s₀))) +ᵥ s₀⟩ := by rfl

@[simp, grind =] theorem outscribedPolygonFrom_apply (poly : Polygon P n) (s₀ : P) (k : Fin n) :
    poly.outscribedPolygonFrom R s₀ k = ((-1 : ℤ) ^ (k.val + 1) •
      ((2 : R) • ∑ j ∈ Finset.Iio k, (-1 : ℤ) ^ j.val • (poly j -ᵥ s₀))) +ᵥ s₀ := by rfl

@[grind =] theorem outscribedPolygonFrom_zero [NeZero n] (poly : Polygon P n) (s₀ : P) :
    poly.outscribedPolygonFrom R s₀ 0 = s₀ := by
  have hIio : Finset.Iio (0 : Fin n) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun j hj ↦ Fin.not_lt_zero j (Finset.mem_Iio.mp hj)
  simp [outscribedPolygonFrom_apply, hIio]

variable [Invertible (2 : R)]

/-- For even `n`, every midpoint polygon has vanishing `Polygon.alternatingVertexSum`. -/
theorem alternatingVertexSum_midpointPolygon (hn : Even n) (S : Polygon P n) :
    (S.midpointPolygon R).alternatingVertexSum = 0 := by
  let p₀ : P := Classical.arbitrary P
  rw [(S.midpointPolygon R).alternatingVertexSum_eq_sum_vsub hn p₀]
  simp_rw [show ∀ i : Fin n, S.midpointPolygon R i -ᵥ p₀ =
      (⅟(2 : R)) • ((S i -ᵥ p₀) + (S (finRotate n i) -ᵥ p₀)) from
    fun i ↦ by rw [midpointPolygon_apply, midpoint_vsub, smul_add],
    smul_comm ((-1 : ℤ) ^ _) (⅟(2 : R)), ← Finset.smul_sum, smul_add,
    Finset.sum_add_distrib, ← rotate_apply S]
  rw [← S.alternatingVertexSum_eq_sum_vsub hn p₀,
    ← S.rotate.alternatingVertexSum_eq_sum_vsub hn p₀,
    S.alternatingVertexSum_rotate hn, add_neg_cancel, smul_zero]

/-- When `Even n` and `poly.alternatingVertexSum = 0`, `poly.outscribedPolygonFrom R s₀` has
midpoint polygon equal to `poly`. -/
theorem midpointPolygon_outscribedPolygonFrom (hn : Even n) {poly : Polygon P n}
    (hsum : poly.alternatingVertexSum = 0) (s₀ : P) :
    (poly.outscribedPolygonFrom R s₀).midpointPolygon R = poly := by
  ext k; apply vsub_left_cancel (p := s₀)
  rw [midpointPolygon_apply, midpoint_vsub, ← smul_add, outscribedPolygonFrom_apply,
    outscribedPolygonFrom_apply, vadd_vsub, vadd_vsub]
  suffices hadd :
      ((-1 : ℤ) ^ (k.val + 1) • ((2 : R) • ∑ j ∈ Finset.Iio k, (-1 : ℤ) ^ j.val • (poly j -ᵥ s₀))) +
      ((-1 : ℤ) ^ ((finRotate n k).val + 1) •
        ((2 : R) • ∑ j ∈ Finset.Iio (finRotate n k), (-1 : ℤ) ^ j.val • (poly j -ᵥ s₀))) =
      (2 : R) • (poly k -ᵥ s₀) by
    rw [hadd, ← mul_smul, invOf_mul_self, one_smul]
  by_cases hlast : k.val + 1 < n
  · have hrot_val : (finRotate n k).val = k.val + 1 := Fin.coe_finRotate_of_add_one_lt hlast
    rw [hrot_val, show Finset.Iio (finRotate n k) = insert k (Finset.Iio k) by
        ext j; simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, hrot_val]
        omega, Finset.sum_insert Finset.notMem_Iio_self, smul_add, pow_succ (-1 : ℤ) (k.val + 1),
      mul_neg_one, neg_zsmul, smul_add, neg_add, add_neg_cancel_comm_assoc,
      smul_comm (2 : R) ((-1 : ℤ) ^ k.val), ← smul_assoc, smul_eq_mul, ← pow_add,
      (show Odd (k.val + 1 + k.val) from ⟨k.val, by omega⟩).neg_one_pow, neg_one_zsmul, neg_neg]
  · have hk_last : k.val + 1 = n := by have := k.isLt; omega
    have hrot_zero : (finRotate n k).val = 0 := by
      rw [Fin.coe_finRotate_eq_ite, ite_eq_left hk_last]
    have hsum_k : (∑ j ∈ Finset.Iio k, (-1 : ℤ) ^ j.val • (poly j -ᵥ s₀)) = poly k -ᵥ s₀ := by
      have htot : ∑ j : Fin n, (-1 : ℤ) ^ j.val • (poly j -ᵥ s₀) = 0 := by
        rw [← poly.alternatingVertexSum_eq_sum_vsub hn s₀, hsum]
      rw [← show insert k (Finset.Iio k) = (Finset.univ : Finset (Fin n)) by
          ext j; simp only [Finset.mem_insert, Finset.mem_Iio, Finset.mem_univ, Fin.ext_iff,
            Fin.lt_def, iff_true]; have := j.isLt; omega,
        Finset.sum_insert Finset.notMem_Iio_self,
        (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp (hk_last.symm ▸ hn))).neg_one_pow,
        neg_one_zsmul] at htot
      exact (neg_add_eq_zero.mp htot).symm
    rw [show Finset.Iio (finRotate n k) = ∅ by
        ext j; simp only [Finset.mem_Iio, Fin.lt_def, hrot_zero, Finset.notMem_empty, iff_false]
        omega, Finset.sum_empty, smul_zero, smul_zero, add_zero, hsum_k, hk_last, hn.neg_one_pow,
      one_zsmul]

/-- **Even-$n$ solvability criterion**: for even `n` and `[Invertible (2 : R)]`, an `n`-gon `poly`
is a midpoint polygon iff `poly.alternatingVertexSum = 0`. -/
theorem exists_midpointPolygon_eq_iff (hn : Even n) (poly : Polygon P n) :
    (∃ S : Polygon P n, S.midpointPolygon R = poly) ↔ poly.alternatingVertexSum = 0 :=
  ⟨fun ⟨S, hS⟩ ↦ hS ▸ S.alternatingVertexSum_midpointPolygon (R := R) hn,
    fun hsum ↦ ⟨poly.outscribedPolygonFrom R (Classical.arbitrary P),
      poly.midpointPolygon_outscribedPolygonFrom hn hsum _⟩⟩

/-- **Alternating-translation characterization of the midpoint fiber** for even `n > 0`. -/
theorem midpointPolygon_eq_iff_vsub_eq (hn : Even n) [NeZero n] (S₁ S₂ : Polygon P n) :
    S₁.midpointPolygon R = S₂.midpointPolygon R ↔
      ∀ i : Fin n, S₂ i -ᵥ S₁ i = (-1 : ℤ) ^ i.val • (S₂ 0 -ᵥ S₁ 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  constructor
  · intro h i
    have hstep : ∀ k : Fin (m + 1),
        S₂ (finRotate (m + 1) k) -ᵥ S₁ (finRotate (m + 1) k) = -(S₂ k -ᵥ S₁ k) := fun k ↦ by
      have h0 : midpoint R (S₂ k) (S₂ (finRotate (m + 1) k)) -ᵥ
          midpoint R (S₁ k) (S₁ (finRotate (m + 1) k)) = 0 := by
        rw [← midpointPolygon_apply, ← midpointPolygon_apply, h, vsub_self]
      rw [midpoint_vsub_midpoint, midpoint_eq_smul_add] at h0
      have h2 := congrArg ((2 : R) • ·) h0
      rw [smul_smul, mul_invOf_self, one_smul, smul_zero] at h2
      exact eq_neg_of_add_eq_zero_right h2
    induction i using Fin.induction with
    | zero => simp
    | succ k ih =>
      conv_lhs => rw [← Fin.finRotate_castSucc k]
      rw [hstep k.castSucc, ih, Fin.val_succ, Fin.val_castSucc, pow_succ, mul_neg_one, neg_zsmul]
  · intro h; ext i; apply vsub_eq_zero_iff_eq.mp
    rw [midpointPolygon_apply, midpointPolygon_apply, midpoint_vsub_midpoint,
      midpoint_eq_smul_add, ← neg_vsub_eq_vsub_rev (S₂ i), ← neg_vsub_eq_vsub_rev (S₂ _),
      h i, h (finRotate (m + 1) i), neg_one_pow_val_finRotate_of_even hn i, neg_zsmul, neg_neg,
      neg_add_cancel, smul_zero]

/-- **Unique outscribed polygon with prescribed initial vertex** when `Even n`, `[NeZero n]`, and
`poly.alternatingVertexSum = 0`. -/
theorem existsUnique_midpointPolygon_eq_and_apply_zero (hn : Even n) [NeZero n]
    {poly : Polygon P n} (hsum : poly.alternatingVertexSum = 0) (s₀ : P) :
    ∃! S : Polygon P n, S.midpointPolygon R = poly ∧ S 0 = s₀ := by
  refine ⟨poly.outscribedPolygonFrom R s₀,
    ⟨poly.midpointPolygon_outscribedPolygonFrom hn hsum s₀, poly.outscribedPolygonFrom_zero s₀⟩, ?_⟩
  rintro S ⟨hmid, h0⟩
  have heq := (midpointPolygon_eq_iff_vsub_eq (R := R) hn S (poly.outscribedPolygonFrom R s₀)).mp
    (hmid.trans (poly.midpointPolygon_outscribedPolygonFrom hn hsum s₀).symm)
  ext i; have hi := heq i; rw [h0, outscribedPolygonFrom_zero, vsub_self, smul_zero] at hi
  exact (vsub_eq_zero_iff_eq.mp hi).symm

variable (R) in
/-- Equivalence `P ≃ {S : Polygon P n // S.midpointPolygon R = poly}` parametrizing the even-gon
midpoint fiber over `poly` with `poly.alternatingVertexSum = 0`. -/
def outscribedFiberEquiv (hn : Even n) [NeZero n] {poly : Polygon P n}
    (hsum : poly.alternatingVertexSum = 0) :
    P ≃ {S : Polygon P n // S.midpointPolygon R = poly} where
  toFun s₀ :=
    ⟨poly.outscribedPolygonFrom R s₀, poly.midpointPolygon_outscribedPolygonFrom hn hsum s₀⟩
  invFun S := S.val 0; left_inv s₀ := poly.outscribedPolygonFrom_zero s₀
  right_inv S := Subtype.ext <|
    ((poly.existsUnique_midpointPolygon_eq_and_apply_zero (R := R) hn hsum (S.val 0)).unique
      ⟨poly.midpointPolygon_outscribedPolygonFrom hn hsum (S.val 0),
        poly.outscribedPolygonFrom_zero (S.val 0)⟩ ⟨S.property, rfl⟩)

@[simp, grind =] theorem outscribedFiberEquiv_apply (hn : Even n) [NeZero n]
    {poly : Polygon P n} (hsum : poly.alternatingVertexSum = 0) (s₀ : P) :
    (poly.outscribedFiberEquiv R hn hsum s₀).val = poly.outscribedPolygonFrom R s₀ := by rfl

@[simp, grind =] theorem outscribedFiberEquiv_symm_apply (hn : Even n) [NeZero n]
    {poly : Polygon P n} (hsum : poly.alternatingVertexSum = 0)
    (S : {S : Polygon P n // S.midpointPolygon R = poly}) :
    (poly.outscribedFiberEquiv R hn hsum).symm S = S.val 0 := by rfl

end EvenMidpointInversion

section EvenFiberInvariance

/-- **Even-$n$ fiber shoelace invariance**: for even `n`, any two `n`-gons having the same midpoint
polygon have identical `Polygon.shoelace ω` for every alternating bilinear map `ω`. -/
theorem shoelace_eq_of_midpointPolygon_eq {R V M P : Type*} {n : ℕ} [CommRing R]
    [Invertible (2 : R)] [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M] [AddTorsor V P]
    (hn : Even n) {ω : V →ₗ[R] V →ₗ[R] M} (hω : ∀ v, ω v v = 0) {S₁ S₂ : Polygon P n}
    (h : S₁.midpointPolygon R = S₂.midpointPolygon R) : S₁.shoelace ω = S₂.shoelace ω := by
  cases n with
  | zero => simp
  | succ m =>
    have hv := (midpointPolygon_eq_iff_vsub_eq (R := R) hn S₁ S₂).mp h
    let p₀ : P := Classical.arbitrary P; set d : V := S₂ 0 -ᵥ S₁ 0
    have hshift : ∀ i : Fin (m + 1), S₂ i -ᵥ p₀ = (S₁ i -ᵥ p₀) + (-1 : ℤ) ^ i.val • d := fun i ↦ by
      rw [← vsub_add_vsub_cancel (S₂ i) (S₁ i) p₀, hv i, add_comm]
    rw [S₁.shoelace_eq_shoelaceAt hω p₀, S₂.shoelace_eq_shoelaceAt hω p₀,
      shoelaceAt_def, shoelaceAt_def]
    simp_rw [show ∀ i : Fin (m + 1), ω (S₂ i -ᵥ p₀) (S₂ (finRotate (m + 1) i) -ᵥ p₀) =
        ω (S₁ i -ᵥ p₀) (S₁ (finRotate (m + 1) i) -ᵥ p₀) +
          ((-1 : ℤ) ^ (finRotate (m + 1) i).val • ω (S₁ (finRotate (m + 1) i) -ᵥ p₀) d -
            (-1 : ℤ) ^ i.val • ω (S₁ i -ᵥ p₀) d) from fun i ↦ by
        rw [hshift i, hshift (finRotate (m + 1) i), neg_one_pow_val_finRotate_of_even hn i,
          neg_zsmul]
        simp only [map_add, LinearMap.add_apply, map_neg, map_zsmul, LinearMap.smul_apply,
          hω d, smul_zero, add_zero, neg_zsmul]
        rw [← LinearMap.IsAlt.neg hω (S₁ (finRotate (m + 1) i) -ᵥ p₀) d, smul_neg]; abel,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [Equiv.sum_comp (finRotate (m + 1)) (fun j ↦ (-1 : ℤ) ^ j.val • ω (S₁ j -ᵥ p₀) d),
      sub_self, add_zero]

/-- **Even-$n$ fiber signed-area invariance**: for even `n`, all outscribed `n`-gons sharing the
same midpoint polygon have identical `Polygon.signedArea o`. -/
theorem signedArea_eq_of_midpointPolygon_eq {E P : Type*} {n : ℕ} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)] [AddTorsor E P] (hn : Even n)
    (o : Orientation ℝ E (Fin 2)) {S₁ S₂ : Polygon P n}
    (h : S₁.midpointPolygon ℝ = S₂.midpointPolygon ℝ) : S₁.signedArea o = S₂.signedArea o := by
  rw [signedArea_def, signedArea_def,
    shoelace_eq_of_midpointPolygon_eq (R := ℝ) hn o.areaForm_apply_self h]

end EvenFiberInvariance

/-! ### Section 4: Concrete Planar Witnesses in `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

open EuclideanGeometry
open scoped EuclideanGeometry

/-- Counterclockwise unit right triangle $((0, 0), (1, 0), (0, 1))$. -/
noncomputable def rightTrianglePolygon : Polygon (EuclideanSpace ℝ (Fin 2)) 3 :=
  ⟨![!₂[0, 0], !₂[1, 0], !₂[0, 1]]⟩

theorem rightTrianglePolygon_def :
    rightTrianglePolygon = ⟨![!₂[0, 0], !₂[1, 0], !₂[0, 1]]⟩ := by rfl

@[simp, grind =] theorem signedArea_rightTrianglePolygon :
    rightTrianglePolygon.signedArea stdPlaneOrientation = 2⁻¹ := by
  rw [signedArea_three, rightTrianglePolygon_def]; simp

@[simp, grind =] theorem alternatingArea_rightTrianglePolygon :
    rightTrianglePolygon.alternatingArea stdPlaneOrientation = -1 := by
  rw [alternatingArea_three, signedArea_rightTrianglePolygon]; norm_num

@[simp, grind =] theorem signedArea_outscribedPolygon_rightTrianglePolygon :
    (rightTrianglePolygon.outscribedPolygon ℝ).signedArea stdPlaneOrientation = 2 := by
  rw [signedArea_outscribedPolygon_three, signedArea_rightTrianglePolygon]; norm_num

@[simp, grind =] theorem alternatingVertexSum_unitSquarePolygon :
    unitSquarePolygon.alternatingVertexSum = 0 := by
  rw [alternatingVertexSum_four]; ext k; fin_cases k <;> simp

/-- First explicit outscribed quadrilateral of `unitSquarePolygon`, anchored at `(0, -1)`. -/
noncomputable def unitSquareOutscribed₁ : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  unitSquarePolygon.outscribedPolygonFrom ℝ !₂[0, -1]

/-- Second explicit outscribed quadrilateral of `unitSquarePolygon`, anchored at `(1, -1)`. -/
noncomputable def unitSquareOutscribed₂ : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  unitSquarePolygon.outscribedPolygonFrom ℝ !₂[1, -1]

theorem unitSquareOutscribed₁_def :
    unitSquareOutscribed₁ = unitSquarePolygon.outscribedPolygonFrom ℝ !₂[0, -1] := by rfl

theorem unitSquareOutscribed₂_def :
    unitSquareOutscribed₂ = unitSquarePolygon.outscribedPolygonFrom ℝ !₂[1, -1] := by rfl

/-- The first outscribed quadrilateral `unitSquareOutscribed₁` has midpoint polygon
`unitSquarePolygon`. -/
theorem midpointPolygon_unitSquareOutscribed₁ :
    unitSquareOutscribed₁.midpointPolygon ℝ = unitSquarePolygon :=
  unitSquarePolygon.midpointPolygon_outscribedPolygonFrom ⟨2, rfl⟩
    alternatingVertexSum_unitSquarePolygon !₂[0, -1]

/-- The second outscribed quadrilateral `unitSquareOutscribed₂` has midpoint polygon
`unitSquarePolygon`. -/
theorem midpointPolygon_unitSquareOutscribed₂ :
    unitSquareOutscribed₂.midpointPolygon ℝ = unitSquarePolygon :=
  unitSquarePolygon.midpointPolygon_outscribedPolygonFrom ⟨2, rfl⟩
    alternatingVertexSum_unitSquarePolygon !₂[1, -1]

/-- The two outscribed quadrilaterals `unitSquareOutscribed₁` and `unitSquareOutscribed₂` are
distinct, demonstrating non-uniqueness in even dimension. -/
theorem unitSquareOutscribed₁_ne_unitSquareOutscribed₂ :
    unitSquareOutscribed₁ ≠ unitSquareOutscribed₂ := by
  intro h; have h0 := congrArg (fun q : Polygon (EuclideanSpace ℝ (Fin 2)) 4 ↦ q 0 0) h
  rw [unitSquareOutscribed₁_def, unitSquareOutscribed₂_def, outscribedPolygonFrom_zero,
    outscribedPolygonFrom_zero] at h0; simp at h0

/-- The two distinct outscribed quadrilaterals `unitSquareOutscribed₁` and `unitSquareOutscribed₂`
have the same signed area. -/
theorem signedArea_unitSquareOutscribed₁_eq_unitSquareOutscribed₂ :
    unitSquareOutscribed₁.signedArea stdPlaneOrientation =
      unitSquareOutscribed₂.signedArea stdPlaneOrientation :=
  signedArea_eq_of_midpointPolygon_eq ⟨2, rfl⟩ stdPlaneOrientation
    (midpointPolygon_unitSquareOutscribed₁.trans midpointPolygon_unitSquareOutscribed₂.symm)

/-- Counterclockwise non-parallelogram right trapezoid $((0, 0), (2, 0), (1, 1), (0, 1))$. -/
noncomputable def unitTrapezoidPolygon : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0], !₂[2, 0], !₂[1, 1], !₂[0, 1]]⟩

theorem unitTrapezoidPolygon_def :
    unitTrapezoidPolygon = ⟨![!₂[0, 0], !₂[2, 0], !₂[1, 1], !₂[0, 1]]⟩ := by rfl

/-- The alternating vertex sum of `unitTrapezoidPolygon` is nonzero. -/
theorem alternatingVertexSum_unitTrapezoidPolygon_ne_zero :
    unitTrapezoidPolygon.alternatingVertexSum ≠ 0 := by
  intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  rw [alternatingVertexSum_four, unitTrapezoidPolygon_def] at h0
  simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.zero_apply] at h0; norm_num at h0

/-- Non-existence witness: `unitTrapezoidPolygon` is not the midpoint polygon of any
quadrilateral. -/
theorem not_exists_midpointPolygon_eq_unitTrapezoidPolygon :
    ¬ ∃ S : Polygon (EuclideanSpace ℝ (Fin 2)) 4, S.midpointPolygon ℝ = unitTrapezoidPolygon := by
  rw [unitTrapezoidPolygon.exists_midpointPolygon_eq_iff (R := ℝ) ⟨2, rfl⟩]
  exact alternatingVertexSum_unitTrapezoidPolygon_ne_zero

end Witnesses

end Polygon
