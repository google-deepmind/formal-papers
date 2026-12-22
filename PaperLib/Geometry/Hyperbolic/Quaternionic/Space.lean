module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Topology.QuaternionicProjectiveSpace.Charts

/-!
# Siegel Domain Model of Quaternionic Hyperbolic Space

This module constructs the Siegel domain model of $n$-dimensional quaternionic hyperbolic space
$\mathbf{H}_{\mathbb{H}}^n$ and its ideal boundary $\partial\mathbf{H}_{\mathbb{H}}^n$ inside
quaternionic projective space `TauCeti.QuaternionicProjectiveSpace n` on ambient carrier
`Fin (n + 1) → ℍ[ℝ]` with signature-$(n, 1)$ Hermitian form `QuaternionicHyperbolic.hermForm`.

## Main declarations

- `QuaternionicHyperbolic.midIdx`, `QuaternionicHyperbolic.midFinset`,
  `QuaternionicHyperbolic.siegelJ`, `QuaternionicHyperbolic.siegelJ_conjTranspose`,
  `QuaternionicHyperbolic.siegelJ_mul_siegelJ`, `QuaternionicHyperbolic.vecScale`: middle-index
  embedding, signature-$(n, 1)$ Siegel Gram matrix, and right scalar multiplication.
- `QuaternionicHyperbolic.hermForm`, `QuaternionicHyperbolic.hermForm_eq`,
  `QuaternionicHyperbolic.hermForm_conj_symm`, `QuaternionicHyperbolic.hermQuad`,
  `QuaternionicHyperbolic.hermForm_self_eq_coe`, `QuaternionicHyperbolic.hermQuad_eq`,
  `QuaternionicHyperbolic.hermQuad_eq_fin`: signature-$(n, 1)$ Hermitian and real quadratic forms.
- `QuaternionicHyperbolic.IsNegative`, `QuaternionicHyperbolic.IsNull`,
  `QuaternionicHyperbolic.IsNonPos`: negative, null, and nonpositive cones in $\mathbb{H}^{n,1}$.
- `QuaternionicHyperbolic.project`, `QuaternionicHyperbolic.project_eq_iff`,
  `QuaternionicHyperbolic.continuous_project`: right projective projection onto
  `TauCeti.QuaternionicProjectiveSpace n`.
- `QuaternionicHyperbolic.interiorSet`, `QuaternionicHyperbolic.boundarySet`,
  `QuaternionicHyperbolic.closureSet`, `QuaternionicHyperbolic.Space`,
  `QuaternionicHyperbolic.Boundary`, `QuaternionicHyperbolic.ClosedSpace`,
  `QuaternionicHyperbolic.coeInterior`, `QuaternionicHyperbolic.coeBoundary`: quaternionic
  hyperbolic space $\mathbf{H}_{\mathbb{H}}^n$, its boundary $\partial\mathbf{H}_{\mathbb{H}}^n$,
  and its closure $\overline{\mathbf{H}_{\mathbb{H}}^n}$ with their subspace topologies.
- `QuaternionicHyperbolic.IsLift`, `QuaternionicHyperbolic.inftyLift`,
  `QuaternionicHyperbolic.originLift`, `QuaternionicHyperbolic.baseLift`,
  `QuaternionicHyperbolic.inftyPoint`, `QuaternionicHyperbolic.originPoint`,
  `QuaternionicHyperbolic.basePoint`, `QuaternionicHyperbolic.stdLift`,
  `QuaternionicHyperbolic.siegelCoord`: homogeneous lifts, distinguished points, standard lifts,
  and Siegel affine coordinates.
- `QuaternionicHyperbolic.hermQuad_pos_of_hermForm_eq_zero`,
  `QuaternionicHyperbolic.reversed_cauchy_schwarz`,
  `QuaternionicHyperbolic.hermForm_ne_zero_of_isNonPos`: signature-$(n, 1)$ orthogonality,
  reversed Cauchy–Schwarz inequality, and nonvanishing pairing on distinct nonpositive lines.
- `QuaternionicHyperbolic.bergmanDist`, `QuaternionicHyperbolic.cosh_half_bergmanDist_sq`,
  `QuaternionicHyperbolic.bergmanDist_eq_zero_iff`, `QuaternionicHyperbolic.verticalGeodesic`,
  `QuaternionicHyperbolic.isLift_verticalGeodesic`,
  `QuaternionicHyperbolic.bergmanDist_geodesic_points`, `QuaternionicHyperbolic.bergmanInfDist`:
  the Bergman distance on $\mathbf{H}_{\mathbb{H}}^n$ and distance to subsets.

## References

* Wensheng Cao, *Congruence classes of points in quaternionic hyperbolic spaces*,
  arXiv:1505.01240 (2015) (source licensed under CC BY 4.0).
-/

public section

open Metric Matrix Set Topology
open scoped Quaternion RightActions

namespace QuaternionicHyperbolic
private lemma q_star_mul_self (q : ℍ[ℝ]) : star q * q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]
private lemma q_re_star_mul_self (q : ℍ[ℝ]) : (star q * q).re = ‖q‖ ^ 2 := by
  rw [q_star_mul_self, Quaternion.re_coe]
private lemma q_norm_sq_eq (q : ℍ[ℝ]) :
    ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
private lemma q_re_star_mul_add (a b : ℍ[ℝ]) :
    (star a * b + star b * a).re = 2 * (star a * b).re := by
  have h : (star b * a).re = (star a * b).re := by
    rw [← Quaternion.re_star (star a * b), star_mul, star_star]
  rw [Quaternion.re_add, h]; ring
private lemma q_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum (QuaternionAlgebra.reₗ (R := ℝ) (-1) 0 (-1)) f s
private lemma q_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : ℍ[ℝ]) = ∑ i ∈ s, (f i : ℍ[ℝ]) :=
  map_sum (algebraMap ℝ ℍ[ℝ]) f s
private lemma q_coe_ne_zero {r : ℝ} (hr : r ≠ 0) : (r : ℍ[ℝ]) ≠ 0 :=
  fun h ↦ hr (by simpa using congrArg QuaternionAlgebra.re h)
private lemma fin_zero_ne_last {n : ℕ} (hn : 1 ≤ n) : (0 : Fin (n + 1)) ≠ Fin.last n := by
  intro h; have hv := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_last] at hv; omega
private lemma fin_last_ne_zero {n : ℕ} (hn : 1 ≤ n) : Fin.last n ≠ (0 : Fin (n + 1)) :=
  (fin_zero_ne_last hn).symm

/-- The middle coordinate index embedding `Fin (n - 1) ↪ Fin (n + 1)` sending `k` to `k + 1`. -/
def midIdx {n : ℕ} (k : Fin (n - 1)) : Fin (n + 1) := ⟨k.val + 1, by omega⟩

theorem midIdx_def {n : ℕ} (k : Fin (n - 1)) : midIdx k = ⟨k.val + 1, by omega⟩ := (rfl)
@[simp] theorem val_midIdx {n : ℕ} (k : Fin (n - 1)) : (midIdx k).val = k.val + 1 := (rfl)

/-- Every middle index `midIdx k` is nonzero. -/
theorem midIdx_ne_zero {n : ℕ} (k : Fin (n - 1)) : midIdx k ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp [midIdx] at this

/-- Every middle index `midIdx k` differs from `Fin.last n`. -/
theorem midIdx_ne_last {n : ℕ} (k : Fin (n - 1)) : midIdx k ≠ Fin.last n := by
  intro h; have := congrArg Fin.val h; simp [midIdx] at this; omega

/-- The embedding `midIdx` is injective. -/
theorem midIdx_injective (n : ℕ) : Function.Injective (@midIdx n) :=
  fun _ _ h ↦ Fin.ext (Nat.succ.inj (congrArg Fin.val h))

/-- The finite set of middle indices `{i : Fin (n + 1) | i ≠ 0 ∧ i ≠ Fin.last n}`. -/
def midFinset (n : ℕ) : Finset (Fin (n + 1)) :=
  (Finset.univ.erase (0 : Fin (n + 1))).erase (Fin.last n)

theorem midFinset_def (n : ℕ) :
    midFinset n = (Finset.univ.erase (0 : Fin (n + 1))).erase (Fin.last n) := (rfl)
@[simp] theorem mem_midFinset_iff {n : ℕ} {i : Fin (n + 1)} :
    i ∈ midFinset n ↔ i ≠ 0 ∧ i ≠ Fin.last n := by simp [midFinset, and_comm]
private lemma sum_univ_split_zero_last {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : 1 ≤ n)
    (f : Fin (n + 1) → α) :
    ∑ i : Fin (n + 1), f i = f 0 + (∑ i ∈ midFinset n, f i) + f (Fin.last n) := by
  have h0 : (0 : Fin (n + 1)) ∈ (Finset.univ : Finset (Fin (n + 1))) := Finset.mem_univ _
  have hlast : Fin.last n ∈ (Finset.univ : Finset (Fin (n + 1))).erase 0 :=
    Finset.mem_erase.mpr ⟨fin_last_ne_zero hn, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ hlast, ← midFinset_def]; abel
private lemma sum_midFinset_eq_sum_fin {α : Type*} [AddCommMonoid α] {n : ℕ}
    (f : Fin (n + 1) → α) : ∑ i ∈ midFinset n, f i = ∑ k : Fin (n - 1), f (midIdx k) := by
  symm
  refine Finset.sum_nbij midIdx (fun k _ ↦ mem_midFinset_iff.mpr
    ⟨midIdx_ne_zero k, midIdx_ne_last k⟩) (fun _ _ _ _ h ↦ midIdx_injective n h) ?_ (fun _ _ ↦ rfl)
  intro i hi
  rcases mem_midFinset_iff.mp (Finset.mem_coe.mp hi) with ⟨h0, hlast⟩
  have hi_pos : 0 < i.val := Nat.pos_of_ne_zero (fun h ↦ h0 (Fin.ext h))
  have hi_lt : i.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h ↦ hlast (Fin.ext h))
  exact ⟨⟨i.val - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
    Fin.ext (by simp only [val_midIdx]; omega)⟩
private lemma fun_ext_zero_last_mid {n : ℕ} {u v : Fin (n + 1) → ℍ[ℝ]}
    (h0 : u 0 = v 0) (hlast : u (Fin.last n) = v (Fin.last n))
    (hmid : ∀ i ∈ midFinset n, u i = v i) : u = v := funext fun i ↦ by
  by_cases hi0 : i = 0
  · subst hi0; exact h0
  · by_cases hil : i = Fin.last n
    · subst hil; exact hlast
    · exact hmid i (mem_midFinset_iff.mpr ⟨hi0, hil⟩)
private lemma fun_ext_zero_last_midIdx {n : ℕ} {u v : Fin (n + 1) → ℍ[ℝ]}
    (h0 : u 0 = v 0) (hlast : u (Fin.last n) = v (Fin.last n))
    (hmid : ∀ k : Fin (n - 1), u (midIdx k) = v (midIdx k)) : u = v :=
  fun_ext_zero_last_mid h0 hlast fun i hi ↦ by
    rcases mem_midFinset_iff.mp hi with ⟨hi0, hil⟩
    have hi_pos : 0 < i.val := Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
    have hi_lt : i.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h ↦ hil (Fin.ext h))
    have hidx : midIdx ⟨i.val - 1, by omega⟩ = i := Fin.ext (by simp [midIdx]; omega)
    rw [← hidx]; exact hmid ⟨i.val - 1, by omega⟩
private lemma mid_diff_sum_eq {n : ℕ} (u v : Fin (n + 1) → ℍ[ℝ]) :
    ∑ k : Fin (n - 1), ‖u (midIdx k) - v (midIdx k)‖ ^ 2 =
      (∑ k : Fin (n - 1), ‖u (midIdx k)‖ ^ 2) + (∑ k : Fin (n - 1), ‖v (midIdx k)‖ ^ 2) -
        2 * ∑ k : Fin (n - 1), (star (v (midIdx k)) * u (midIdx k)).re := by
  have hterm : ∀ k : Fin (n - 1), ‖u (midIdx k) - v (midIdx k)‖ ^ 2 =
      ‖u (midIdx k)‖ ^ 2 + ‖v (midIdx k)‖ ^ 2 -
        2 * (star (v (midIdx k)) * u (midIdx k)).re := fun k ↦ by
    rw [← q_re_star_mul_self]
    simp only [star_sub, sub_mul, mul_sub, Quaternion.re_sub, q_re_star_mul_self]
    have hsym : (star (u (midIdx k)) * v (midIdx k)).re =
        (star (v (midIdx k)) * u (midIdx k)).re := by
      rw [← Quaternion.re_star (star (v (midIdx k)) * u (midIdx k)), star_mul, star_star]
    rw [hsym]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

section MatrixAndScale

/-- The signature-$(n, 1)$ Siegel Hermitian Gram matrix $J$ on $\mathbb{H}^{n+1}$. -/
def siegelJ (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ] :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = Fin.last n then 1
    else if i = Fin.last n ∧ j = 0 then 1
    else if i ≠ 0 ∧ i ≠ Fin.last n ∧ i = j then 1 else 0

theorem siegelJ_def (n : ℕ) : siegelJ n = Matrix.of fun i j ↦
    if i = 0 ∧ j = Fin.last n then 1
    else if i = Fin.last n ∧ j = 0 then 1
    else if i ≠ 0 ∧ i ≠ Fin.last n ∧ i = j then 1 else 0 := (rfl)
@[simp] theorem siegelJ_apply (n : ℕ) (i j : Fin (n + 1)) : siegelJ n i j =
    if i = 0 ∧ j = Fin.last n then 1
    else if i = Fin.last n ∧ j = 0 then 1
    else if i ≠ 0 ∧ i ≠ Fin.last n ∧ i = j then 1 else 0 := (rfl)

/-- The Siegel Gram matrix `siegelJ n` is Hermitian: $J^* = J$. -/
@[simp] theorem siegelJ_conjTranspose (n : ℕ) : (siegelJ n)ᴴ = siegelJ n := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [conjTranspose_apply, siegelJ_apply]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 <;>
    simp only [star_one, star_zero] <;> grind
@[simp] theorem siegelJ_mulVec_zero {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) :
    (siegelJ n *ᵥ z) 0 = z (Fin.last n) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (Fin.last n)]
  · simp [siegelJ_apply]
  · intro j _ hj
    have h0 : siegelJ n 0 j = 0 := by
      simp only [siegelJ_apply, true_and, hj, ↓reduceIte, ne_eq, not_true_eq_false, false_and]
      split_ifs with h; exacts [absurd (h.2.trans h.1) hj, rfl]
    rw [h0, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
@[simp] theorem siegelJ_mulVec_last {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) :
    (siegelJ n *ᵥ z) (Fin.last n) = z 0 := by
  rw [mulVec, dotProduct, Finset.sum_eq_single 0]
  · have h1 : siegelJ n (Fin.last n) 0 = 1 := by
      simp only [siegelJ_apply, and_true]; split_ifs <;> rfl
    rw [h1, one_mul]
  · intro j _ hj
    have h0 : siegelJ n (Fin.last n) j = 0 := by
      simp only [siegelJ_apply, hj, and_false, ↓reduceIte, ne_eq, not_true_eq_false, false_and]
      split_ifs with h; exacts [absurd (h.2.trans h.1) hj, rfl]
    rw [h0, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Middle coordinates of $J z$: $(J z)_i = z_i$ for $i \ne 0, \mathrm{last}\; n$. -/
theorem siegelJ_mulVec_mid {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) {i : Fin (n + 1)}
    (h0 : i ≠ 0) (hlast : i ≠ Fin.last n) : (siegelJ n *ᵥ z) i = z i := by
  rw [mulVec, dotProduct, Finset.sum_eq_single i]
  · simp [siegelJ_apply, h0, hlast]
  · intro j _ hj; simp [siegelJ_apply, h0, hlast, Ne.symm hj]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
@[simp] theorem siegelJ_mulVec_midIdx {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) (k : Fin (n - 1)) :
    (siegelJ n *ᵥ z) (midIdx k) = z (midIdx k) :=
  siegelJ_mulVec_mid z (midIdx_ne_zero k) (midIdx_ne_last k)

/-- The Siegel Gram matrix is an involution for $n \ge 1$: $J^2 = I_{n+1}$. -/
@[simp] theorem siegelJ_mul_siegelJ {n : ℕ} (hn : 1 ≤ n) : siegelJ n * siegelJ n = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi0 : i = 0
  · subst hi0; rw [Finset.sum_eq_single (Fin.last n)]
    · by_cases hj0 : j = 0
      · subst hj0; simp [siegelJ_apply, fin_last_ne_zero hn]
      · simp [siegelJ_apply, hj0, Ne.symm hj0, fin_last_ne_zero hn]
    · intro k _ hk; simp [siegelJ_apply, hk, fin_zero_ne_last hn]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · by_cases hil : i = Fin.last n
    · subst hil; rw [Finset.sum_eq_single 0]
      · by_cases hjl : j = Fin.last n
        · subst hjl; simp [siegelJ_apply, fin_last_ne_zero hn]
        · simp [siegelJ_apply, hjl, Ne.symm hjl, fin_last_ne_zero hn, fin_zero_ne_last hn]
      · intro k _ hk; simp [siegelJ_apply, hk, fin_last_ne_zero hn]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij; simp [siegelJ_apply, hi0, hil]
        · simp [siegelJ_apply, hi0, hil, hij]
      · intro k _ hk; simp [siegelJ_apply, hi0, hil, Ne.symm hk]
      · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Right quaternionic scalar multiplication on $\mathbb{H}^{n+1}$: $(z \cdot q)_i = z_i q$. -/
def vecScale {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) (q : ℍ[ℝ]) : Fin (n + 1) → ℍ[ℝ] :=
  fun i ↦ z i * q

theorem vecScale_def {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) (q : ℍ[ℝ]) :
    vecScale z q = fun i ↦ z i * q := (rfl)

@[simp, grind =] theorem vecScale_apply {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) (q : ℍ[ℝ])
    (i : Fin (n + 1)) : vecScale z q i = z i * q := (rfl)
@[simp] theorem vecScale_one {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) : vecScale z 1 = z :=
  funext fun i ↦ mul_one (z i)
@[simp] theorem vecScale_zero {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) : vecScale z 0 = 0 :=
  funext fun i ↦ mul_zero (z i)
@[simp] theorem zero_vecScale {n : ℕ} (q : ℍ[ℝ]) :
    vecScale (0 : Fin (n + 1) → ℍ[ℝ]) q = 0 := funext fun _ ↦ zero_mul q
@[simp] theorem vecScale_mul {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) (p q : ℍ[ℝ]) :
    vecScale (vecScale z p) q = vecScale z (p * q) := funext fun i ↦ mul_assoc (z i) p q
@[simp] theorem vecScale_add_left {n : ℕ} (z w : Fin (n + 1) → ℍ[ℝ]) (q : ℍ[ℝ]) :
    vecScale (z + w) q = vecScale z q + vecScale w q := funext fun i ↦ add_mul (z i) (w i) q
@[simp] theorem vecScale_add_right {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) (p q : ℍ[ℝ]) :
    vecScale z (p + q) = vecScale z p + vecScale z q := funext fun i ↦ mul_add (z i) p q
@[simp] theorem vecScale_neg_left {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) (q : ℍ[ℝ]) :
    vecScale (-z) q = -vecScale z q := funext fun i ↦ neg_mul (z i) q
@[simp] theorem vecScale_neg_right {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) (q : ℍ[ℝ]) :
    vecScale z (-q) = -vecScale z q := funext fun i ↦ mul_neg (z i) q
@[simp] theorem mulVec_vecScale {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ])
    (z : Fin (n + 1) → ℍ[ℝ]) (q : ℍ[ℝ]) : A *ᵥ vecScale z q = vecScale (A *ᵥ z) q :=
  funext fun i ↦ by simp only [mulVec, dotProduct, vecScale_apply, Finset.sum_mul, mul_assoc]
@[simp] theorem vecScale_eq_zero_iff {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} {q : ℍ[ℝ]} :
    vecScale z q = 0 ↔ z = 0 ∨ q = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun hz ↦ by simp [hz]) (fun hq ↦ by simp [hq])⟩
  by_cases hq : q = 0
  · exact Or.inr hq
  · exact Or.inl (funext fun i ↦ (mul_eq_zero.mp (congrFun h i)).resolve_right hq)

end MatrixAndScale

section HermitianForm

/-- The signature-$(n, 1)$ quaternionic Hermitian form $\langle z, w\rangle = w^* J z$. -/
def hermForm {n : ℕ} (z w : Fin (n + 1) → ℍ[ℝ]) : ℍ[ℝ] := star w ⬝ᵥ (siegelJ n *ᵥ z)

theorem hermForm_def {n : ℕ} (z w : Fin (n + 1) → ℍ[ℝ]) :
    hermForm z w = star w ⬝ᵥ (siegelJ n *ᵥ z) := (rfl)

/-- Explicit coordinate expansion of `hermForm` for $n \ge 1$. -/
theorem hermForm_eq {n : ℕ} (hn : 1 ≤ n) (z w : Fin (n + 1) → ℍ[ℝ]) :
    hermForm z w = star (w 0) * z (Fin.last n) +
      (∑ i ∈ midFinset n, star (w i) * z i) + star (w (Fin.last n)) * z 0 := by
  rw [hermForm_def, dotProduct, sum_univ_split_zero_last hn]
  simp only [Pi.star_apply, siegelJ_mulVec_zero, siegelJ_mulVec_last]; congr 2
  exact Finset.sum_congr rfl fun i hi ↦ by
    rcases mem_midFinset_iff.mp hi with ⟨h0, hlast⟩; rw [siegelJ_mulVec_mid z h0 hlast]

/-- Coordinate expansion of `hermForm` with middle sum indexed over `Fin (n - 1)`. -/
theorem hermForm_eq_fin {n : ℕ} (hn : 1 ≤ n) (z w : Fin (n + 1) → ℍ[ℝ]) :
    hermForm z w = star (w 0) * z (Fin.last n) +
      (∑ k : Fin (n - 1), star (w (midIdx k)) * z (midIdx k)) + star (w (Fin.last n)) * z 0 := by
  rw [hermForm_eq hn, sum_midFinset_eq_sum_fin]

/-- Conjugate symmetry of `hermForm`: $\langle w, z\rangle = \overline{\langle z, w\rangle}$. -/
theorem hermForm_conj_symm {n : ℕ} (z w : Fin (n + 1) → ℍ[ℝ]) :
    hermForm w z = star (hermForm z w) := by
  by_cases hn : 1 ≤ n
  · rw [hermForm_eq hn, hermForm_eq hn]; simp only [star_add, star_sum, star_mul, star_star]; abel
  · obtain rfl : n = 0 := by omega
    rw [hermForm_def, hermForm_def, dotProduct, dotProduct, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Pi.star_apply, siegelJ_mulVec_zero, Fin.last_zero, star_mul, star_star]

/-- Symmetry of the modulus of `hermForm`: $\|\langle w, z\rangle\| = \|\langle z, w\rangle\|$. -/
theorem norm_hermForm_comm {n : ℕ} (z w : Fin (n + 1) → ℍ[ℝ]) :
    ‖hermForm w z‖ = ‖hermForm z w‖ := by rw [hermForm_conj_symm, norm_star]
@[simp] theorem hermForm_add_left {n : ℕ} (z₁ z₂ w : Fin (n + 1) → ℍ[ℝ]) :
    hermForm (z₁ + z₂) w = hermForm z₁ w + hermForm z₂ w := by
  simp only [hermForm_def, mulVec_add, dotProduct_add]
@[simp] theorem hermForm_add_right {n : ℕ} (z w₁ w₂ : Fin (n + 1) → ℍ[ℝ]) :
    hermForm z (w₁ + w₂) = hermForm z w₁ + hermForm z w₂ := by
  simp only [hermForm_def, star_add, add_dotProduct]
@[simp] theorem hermForm_sub_left {n : ℕ} (z₁ z₂ w : Fin (n + 1) → ℍ[ℝ]) :
    hermForm (z₁ - z₂) w = hermForm z₁ w - hermForm z₂ w := by
  simp only [hermForm_def, mulVec_sub, dotProduct_sub]
@[simp] theorem hermForm_sub_right {n : ℕ} (z w₁ w₂ : Fin (n + 1) → ℍ[ℝ]) :
    hermForm z (w₁ - w₂) = hermForm z w₁ - hermForm z w₂ := by
  simp only [hermForm_def, star_sub, sub_dotProduct]
@[simp] theorem hermForm_neg_left {n : ℕ} (z w : Fin (n + 1) → ℍ[ℝ]) :
    hermForm (-z) w = -hermForm z w := by simp only [hermForm_def, mulVec_neg, dotProduct_neg]
@[simp] theorem hermForm_neg_right {n : ℕ} (z w : Fin (n + 1) → ℍ[ℝ]) :
    hermForm z (-w) = -hermForm z w := by simp only [hermForm_def, star_neg, neg_dotProduct]
@[simp] theorem hermForm_zero_left {n : ℕ} (w : Fin (n + 1) → ℍ[ℝ]) :
    hermForm 0 w = 0 := by simp only [hermForm_def, mulVec_zero, dotProduct_zero]
@[simp] theorem hermForm_zero_right {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) :
    hermForm z 0 = 0 := by simp only [hermForm_def, star_zero, zero_dotProduct]
@[simp] theorem hermForm_vecScale_left {n : ℕ} (z w : Fin (n + 1) → ℍ[ℝ]) (q : ℍ[ℝ]) :
    hermForm (vecScale z q) w = hermForm z w * q := by
  simp only [hermForm_def, mulVec_vecScale, dotProduct, vecScale_apply, Finset.sum_mul, mul_assoc]
@[simp] theorem hermForm_vecScale_right {n : ℕ} (z w : Fin (n + 1) → ℍ[ℝ]) (q : ℍ[ℝ]) :
    hermForm z (vecScale w q) = star q * hermForm z w := by
  rw [hermForm_conj_symm, hermForm_vecScale_left, star_mul, ← hermForm_conj_symm]

/-- The real Hermitian quadratic form $\mathrm{Re}\langle z, z\rangle$. -/
def hermQuad {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) : ℝ := (hermForm z z).re

theorem hermQuad_def {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) : hermQuad z = (hermForm z z).re := (rfl)

/-- Diagonal evaluation of `hermForm` is real and equals `(hermQuad z : ℍ[ℝ])`. -/
theorem hermForm_self_eq_coe {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) :
    hermForm z z = (hermQuad z : ℍ[ℝ]) := by
  have h := hermForm_conj_symm z z
  have hi : (hermForm z z).imI = 0 := by
    have := congrArg QuaternionAlgebra.imI h; simp only [Quaternion.imI_star] at this; linarith
  have hj : (hermForm z z).imJ = 0 := by
    have := congrArg QuaternionAlgebra.imJ h; simp only [Quaternion.imJ_star] at this; linarith
  have hk : (hermForm z z).imK = 0 := by
    have := congrArg QuaternionAlgebra.imK h; simp only [Quaternion.imK_star] at this; linarith
  exact QuaternionAlgebra.ext (by simp [hermQuad_def]) (by simp [hi]) (by simp [hj]) (by simp [hk])
@[simp] theorem hermQuad_zero {n : ℕ} : hermQuad (0 : Fin (n + 1) → ℍ[ℝ]) = 0 := by
  simp [hermQuad_def]
@[simp] theorem hermQuad_neg {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) : hermQuad (-z) = hermQuad z := by
  simp [hermQuad_def]
@[simp] theorem hermQuad_vecScale {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) (q : ℍ[ℝ]) :
    hermQuad (vecScale z q) = ‖q‖ ^ 2 * hermQuad z := by
  rw [hermQuad_def, hermForm_vecScale_left, hermForm_vecScale_right, hermForm_self_eq_coe]
  rw [show star q * (hermQuad z : ℍ[ℝ]) * q = (hermQuad z : ℍ[ℝ]) * (star q * q) by
    rw [← Quaternion.coe_commutes, mul_assoc]]
  rw [q_star_mul_self, ← Quaternion.coe_mul, Quaternion.re_coe, mul_comm]

/-- Polarization identity for `hermQuad`. -/
theorem hermQuad_add {n : ℕ} (z w : Fin (n + 1) → ℍ[ℝ]) :
    hermQuad (z + w) = hermQuad z + 2 * (hermForm z w).re + hermQuad w := by
  rw [hermQuad_def, hermForm_add_left, hermForm_add_right, hermForm_add_right]
  have hsym : (hermForm w z).re = (hermForm z w).re := by
    rw [hermForm_conj_symm, Quaternion.re_star]
  simp only [Quaternion.re_add, hermQuad_def, hsym]; ring

/-- Explicit formula for `hermQuad` when $n \ge 1$. -/
theorem hermQuad_eq {n : ℕ} (hn : 1 ≤ n) (z : Fin (n + 1) → ℍ[ℝ]) :
    hermQuad z = 2 * (star (z 0) * z (Fin.last n)).re + ∑ i ∈ midFinset n, ‖z i‖ ^ 2 := by
  rw [hermQuad_def, hermForm_eq hn, Quaternion.re_add, Quaternion.re_add, q_re_sum]
  have hpair : (star (z 0) * z (Fin.last n)).re + (star (z (Fin.last n)) * z 0).re =
      2 * (star (z 0) * z (Fin.last n)).re := by rw [← Quaternion.re_add, q_re_star_mul_add]
  have hmid : ∑ i ∈ midFinset n, (star (z i) * z i).re = ∑ i ∈ midFinset n, ‖z i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ q_re_star_mul_self (z i)
  rw [hmid]; linarith

/-- Explicit formula for `hermQuad` with middle sum indexed over `Fin (n - 1)`. -/
theorem hermQuad_eq_fin {n : ℕ} (hn : 1 ≤ n) (z : Fin (n + 1) → ℍ[ℝ]) :
    hermQuad z = 2 * (star (z 0) * z (Fin.last n)).re + ∑ k : Fin (n - 1), ‖z (midIdx k)‖ ^ 2 := by
  rw [hermQuad_eq hn, sum_midFinset_eq_sum_fin]

end HermitianForm

section Cones

/-- Negative cone $V_- = \{z \in \mathbb{H}^{n,1} \mid \langle z, z\rangle < 0\}$. -/
def IsNegative {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) : Prop := hermQuad z < 0

/-- Null cone $V_0 = \{z \in \mathbb{H}^{n,1} \setminus \{0\} \mid \langle z, z\rangle = 0\}$. -/
def IsNull {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) : Prop := z ≠ 0 ∧ hermQuad z = 0

/-- Nonpositive cone $V_- \cup V_0 = \{z \ne 0 \mid \langle z, z\rangle \le 0\}$. -/
def IsNonPos {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) : Prop := z ≠ 0 ∧ hermQuad z ≤ 0

@[simp, grind =] theorem isNegative_iff {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} :
    IsNegative z ↔ hermQuad z < 0 := Iff.rfl
@[simp, grind =] theorem isNull_iff {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} :
    IsNull z ↔ z ≠ 0 ∧ hermQuad z = 0 := Iff.rfl
@[simp, grind =] theorem isNonPos_iff {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} :
    IsNonPos z ↔ z ≠ 0 ∧ hermQuad z ≤ 0 := Iff.rfl

/-- Every negative vector is nonzero. -/
theorem IsNegative.ne_zero {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} (hz : IsNegative z) : z ≠ 0 := by
  intro h0; rw [isNegative_iff, h0, hermQuad_zero] at hz; exact lt_irrefl 0 hz

/-- Every null vector is nonzero. -/
theorem IsNull.ne_zero {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} (hz : IsNull z) : z ≠ 0 :=
  (isNull_iff.mp hz).1

/-- Every null vector has vanishing `hermQuad`. -/
theorem IsNull.hermQuad_eq_zero {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} (hz : IsNull z) :
    hermQuad z = 0 := (isNull_iff.mp hz).2

/-- Every nonpositive vector is nonzero. -/
theorem IsNonPos.ne_zero {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} (hz : IsNonPos z) : z ≠ 0 :=
  (isNonPos_iff.mp hz).1

/-- Every nonpositive vector has nonpositive `hermQuad`. -/
theorem IsNonPos.hermQuad_nonpos {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} (hz : IsNonPos z) :
    hermQuad z ≤ 0 := (isNonPos_iff.mp hz).2

/-- Every negative vector lies in the nonpositive cone. -/
theorem IsNegative.isNonPos {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} (hz : IsNegative z) :
    IsNonPos z := ⟨hz.ne_zero, hz.le⟩

/-- Every null vector lies in the nonpositive cone. -/
theorem IsNull.isNonPos {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} (hz : IsNull z) : IsNonPos z :=
  ⟨hz.ne_zero, hz.hermQuad_eq_zero.le⟩

/-- The nonpositive cone decomposes into the negative and null cones. -/
theorem isNonPos_iff_isNegative_or_isNull {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} :
    IsNonPos z ↔ IsNegative z ∨ IsNull z := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim IsNegative.isNonPos IsNull.isNonPos⟩
  exact h.hermQuad_nonpos.lt_or_eq.elim Or.inl fun heq ↦ Or.inr ⟨h.ne_zero, heq⟩

theorem isNegative_vecScale_iff {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} {q : ℍ[ℝ]} (hq : q ≠ 0) :
    IsNegative (vecScale z q) ↔ IsNegative z := by
  have hq2 : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hq)
  rw [isNegative_iff, isNegative_iff, hermQuad_vecScale]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hq2 h⟩

theorem isNull_vecScale_iff {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} {q : ℍ[ℝ]} (hq : q ≠ 0) :
    IsNull (vecScale z q) ↔ IsNull z := by
  have hq2 : ‖q‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hq)).ne'
  rw [isNull_iff, isNull_iff, ne_eq, vecScale_eq_zero_iff, hermQuad_vecScale, mul_eq_zero]
  simp only [hq, hq2, or_false, false_or, ne_eq]

theorem isNonPos_vecScale_iff {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} {q : ℍ[ℝ]} (hq : q ≠ 0) :
    IsNonPos (vecScale z q) ↔ IsNonPos z := by
  have hq2 : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hq)
  rw [isNonPos_iff, isNonPos_iff, ne_eq, vecScale_eq_zero_iff, hermQuad_vecScale]
  simp only [hq, or_false, ne_eq]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonpos_of_nonneg_of_nonpos hq2.le h⟩

/-- Right scaling of a negative vector by $q \ne 0$ is negative. -/
theorem IsNegative.vecScale {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} (hz : IsNegative z)
    {q : ℍ[ℝ]} (hq : q ≠ 0) : IsNegative (vecScale z q) := (isNegative_vecScale_iff hq).mpr hz

/-- Right scaling of a null vector by $q \ne 0$ is null. -/
theorem IsNull.vecScale {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} (hz : IsNull z)
    {q : ℍ[ℝ]} (hq : q ≠ 0) : IsNull (vecScale z q) := (isNull_vecScale_iff hq).mpr hz

/-- Right scaling of a nonpositive vector by $q \ne 0$ is nonpositive. -/
theorem IsNonPos.vecScale {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} (hz : IsNonPos z)
    {q : ℍ[ℝ]} (hq : q ≠ 0) : IsNonPos (vecScale z q) := (isNonPos_vecScale_iff hq).mpr hz

/-- Every negative vector in $\mathbb{H}^{n,1}$ ($n \ge 1$) has nonzero last coordinate. -/
theorem last_ne_zero_of_isNegative {n : ℕ} (hn : 1 ≤ n) {z : Fin (n + 1) → ℍ[ℝ]}
    (hz : IsNegative z) : z (Fin.last n) ≠ 0 := by
  intro hlast
  rw [isNegative_iff, hermQuad_eq hn, hlast, mul_zero, Quaternion.re_zero, mul_zero, zero_add] at hz
  linarith [Finset.sum_nonneg fun i (_ : i ∈ midFinset n) ↦ sq_nonneg ‖z i‖]

/-- Every negative vector in $\mathbb{H}^{n,1}$ ($n \ge 1$) has nonzero first coordinate. -/
theorem zero_ne_zero_of_isNegative {n : ℕ} (hn : 1 ≤ n) {z : Fin (n + 1) → ℍ[ℝ]}
    (hz : IsNegative z) : z 0 ≠ 0 := by
  intro h0
  rw [isNegative_iff, hermQuad_eq hn, h0, star_zero, zero_mul, Quaternion.re_zero, mul_zero,
    zero_add] at hz
  linarith [Finset.sum_nonneg fun i (_ : i ∈ midFinset n) ↦ sq_nonneg ‖z i‖]
private lemma mid_eq_zero_of_nonpos_of_last_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {z : Fin (n + 1) → ℍ[ℝ]} (hq : hermQuad z ≤ 0) (hlast : z (Fin.last n) = 0) :
    ∀ i ∈ midFinset n, z i = 0 := by
  rw [hermQuad_eq hn, hlast, mul_zero, Quaternion.re_zero, mul_zero, zero_add] at hq
  intro i hi
  have hle : ‖z i‖ ^ 2 ≤ 0 :=
    (Finset.single_le_sum (f := fun j ↦ ‖z j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hi).trans hq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
private lemma zero_ne_zero_of_nonpos_of_last_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {z : Fin (n + 1) → ℍ[ℝ]} (hz : IsNonPos z) (hlast : z (Fin.last n) = 0) :
    z 0 ≠ 0 := fun h0 ↦
  hz.ne_zero (fun_ext_zero_last_mid h0 hlast
    (mid_eq_zero_of_nonpos_of_last_eq_zero hn hz.hermQuad_nonpos hlast))
private lemma last_eq_zero_of_orth_nonpos_last_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {z w : Fin (n + 1) → ℍ[ℝ]} (hw : IsNonPos w) (hw_last : w (Fin.last n) = 0)
    (horth : hermForm z w = 0) : z (Fin.last n) = 0 := by
  have hw_mid := mid_eq_zero_of_nonpos_of_last_eq_zero hn hw.hermQuad_nonpos hw_last
  have hw0 := zero_ne_zero_of_nonpos_of_last_eq_zero hn hw hw_last
  rw [hermForm_eq hn, hw_last, star_zero, zero_mul, add_zero,
    Finset.sum_eq_zero (fun i hi ↦ by rw [hw_mid i hi, star_zero, zero_mul]), add_zero] at horth
  exact (mul_eq_zero.mp horth).resolve_left (star_ne_zero.mpr hw0)

end Cones

section ProjectiveProjection

private lemma toLp_ne_zero {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} (hz : z ≠ 0) :
    (WithLp.toLp 2 z : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ[ℝ]) ≠ 0 := fun h ↦
  hz (funext fun i ↦ congrArg (fun v : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ[ℝ] ↦ v i) h)

private noncomputable def toUnitSphere {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) (hz : z ≠ 0) :
    sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ[ℝ]) 1 :=
  ⟨NormedSpace.normalize (WithLp.toLp 2 z),
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (toLp_ne_zero hz))⟩

/-- Right projective projection
$\mathbb{P} : \mathbb{H}^{n+1} \setminus \{0\} \to \mathbb{H}\mathrm{P}^n$. -/
noncomputable def project {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) (hz : z ≠ 0) :
    TauCeti.QuaternionicProjectiveSpace n :=
  TauCeti.QuaternionicProjectiveSpace.mk n
    ⟨NormedSpace.normalize (WithLp.toLp 2 z),
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize fun h ↦
        hz (funext fun i ↦ congrArg (fun v : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ[ℝ] ↦ v i) h))⟩

theorem project_def {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) (hz : z ≠ 0) :
    project z hz = TauCeti.QuaternionicProjectiveSpace.mk n
      ⟨NormedSpace.normalize (WithLp.toLp 2 z),
        mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize fun h ↦
          hz (funext fun i ↦ congrArg (fun v : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ[ℝ] ↦ v i) h))⟩ :=
  (rfl)

private lemma project_eq_mk_toUnitSphere {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) (hz : z ≠ 0) :
    project z hz = TauCeti.QuaternionicProjectiveSpace.mk n (toUnitSphere z hz) := rfl

/-- Two nonzero vectors in $\mathbb{H}^{n+1}$ have the same projective image iff they differ by
right multiplication by a nonzero quaternion. -/
theorem project_eq_iff {n : ℕ} {z w : Fin (n + 1) → ℍ[ℝ]} (hz : z ≠ 0) (hw : w ≠ 0) :
    project z hz = project w hw ↔ ∃ q : ℍ[ℝ], q ≠ 0 ∧ w = vecScale z q := by
  have hz' : ‖(WithLp.toLp 2 z : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ[ℝ])‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (toLp_ne_zero hz)
  have hw' : ‖(WithLp.toLp 2 w : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ[ℝ])‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (toLp_ne_zero hw)
  rw [project_eq_mk_toUnitSphere, project_eq_mk_toUnitSphere,
    TauCeti.QuaternionicProjectiveSpace.mk_eq_mk_iff]
  constructor
  · rintro ⟨u, hu⟩
    have hu_ne : (u : ℍ[ℝ]) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp u.property]; exact one_ne_zero)
    set r : ℝ := ‖(WithLp.toLp 2 w : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ[ℝ])‖ *
      ‖(WithLp.toLp 2 z : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ[ℝ])‖⁻¹
    refine ⟨(r : ℍ[ℝ]) * (u : ℍ[ℝ])⁻¹,
      mul_ne_zero (q_coe_ne_zero (mul_ne_zero hw' (inv_ne_zero hz'))) (inv_ne_zero hu_ne),
      funext fun i ↦ ?_⟩
    have hi := congrArg (fun v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ[ℝ]) 1 ↦ v.val i) hu
    simp only [TauCeti.Sphere.coe_op_sphere_smul, PiLp.smul_apply, op_smul_eq_mul,
      MulOpposite.unop_op, toUnitSphere, NormedSpace.normalize, ← Quaternion.coe_mul_eq_smul] at hi
    have hmul : w i * (u : ℍ[ℝ]) = (r : ℍ[ℝ]) * z i := by
      have hleft := congrArg (fun x : ℍ[ℝ] ↦
        (‖(WithLp.toLp 2 w : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ[ℝ])‖ : ℍ[ℝ]) * x) hi
      dsimp only at hleft
      rw [← mul_assoc, ← mul_assoc, ← Quaternion.coe_mul, mul_inv_cancel₀ hw', Quaternion.coe_one,
        one_mul, ← mul_assoc, ← Quaternion.coe_mul] at hleft
      exact hleft
    have hright := congrArg (fun x : ℍ[ℝ] ↦ x * (u : ℍ[ℝ])⁻¹) hmul
    simp only [mul_assoc, mul_inv_cancel₀ hu_ne, mul_one] at hright
    rw [hright, vecScale_apply, ← mul_assoc (z i), ← Quaternion.coe_commutes r (z i), mul_assoc]
  · rintro ⟨q, hq, rfl⟩
    have hqn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
    have hwnorm : ‖(WithLp.toLp 2 (vecScale z q) : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ[ℝ])‖ =
        ‖q‖ * ‖(WithLp.toLp 2 z : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ[ℝ])‖ := by
      rw [show (WithLp.toLp 2 (vecScale z q) : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ[ℝ]) =
          (WithLp.toLp 2 z : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ[ℝ]) <• q from
        PiLp.ext fun i ↦ by simp [vecScale_apply], norm_smul, MulOpposite.norm_op]
    refine ⟨⟨(‖q‖ : ℍ[ℝ]) * q⁻¹, mem_sphere_zero_iff_norm.mpr (by simp [norm_mul, norm_inv, hqn])⟩,
      Subtype.ext (PiLp.ext fun i ↦ ?_)⟩
    simp only [TauCeti.Sphere.coe_op_sphere_smul, PiLp.smul_apply, op_smul_eq_mul,
      MulOpposite.unop_op, toUnitSphere, NormedSpace.normalize, ← Quaternion.coe_mul_eq_smul,
      vecScale_apply, hwnorm, mul_inv, Quaternion.coe_mul]
    set az : ℍ[ℝ] := ((‖(WithLp.toLp 2 z : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ[ℝ])‖⁻¹ : ℝ) : ℍ[ℝ])
    set aq : ℍ[ℝ] := ((‖q‖⁻¹ : ℝ) : ℍ[ℝ])
    have haq : aq * (‖q‖ : ℍ[ℝ]) = 1 := by
      dsimp only [aq]; rw [← Quaternion.coe_mul, inv_mul_cancel₀ hqn, Quaternion.coe_one]
    calc aq * az * (z i * q) * ((‖q‖ : ℍ[ℝ]) * q⁻¹)
      _ = aq * az * (z i * (q * q⁻¹) * (‖q‖ : ℍ[ℝ])) := by
          rw [Quaternion.coe_commutes ‖q‖ q⁻¹]; simp only [mul_assoc]
      _ = aq * (az * (‖q‖ : ℍ[ℝ])) * z i := by
          rw [mul_inv_cancel₀ hq, mul_one, ← Quaternion.coe_commutes ‖q‖ (z i)]
          simp only [mul_assoc]
      _ = (aq * (‖q‖ : ℍ[ℝ])) * (az * z i) := by
          rw [← Quaternion.coe_commutes ‖q‖ az]; simp only [mul_assoc]
      _ = az * z i := by rw [haq, one_mul]
@[simp] theorem project_vecScale {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} (hz : z ≠ 0)
    {q : ℍ[ℝ]} (hq : q ≠ 0) : project (vecScale z q) (by simp [hz, hq]) = project z hz :=
  ((project_eq_iff hz (by simp [hz, hq])).mpr ⟨q, hq, rfl⟩).symm

/-- Every point in `TauCeti.QuaternionicProjectiveSpace n` is in the image of `project`. -/
theorem project_surjective (n : ℕ) (p : TauCeti.QuaternionicProjectiveSpace n) :
    ∃ (z : Fin (n + 1) → ℍ[ℝ]) (hz : z ≠ 0), project z hz = p := by
  obtain ⟨v, rfl⟩ := TauCeti.QuaternionicProjectiveSpace.mk_surjective n p
  have hv_norm : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
  have hz : (WithLp.ofLp v.val : Fin (n + 1) → ℍ[ℝ]) ≠ 0 := by
    intro h; have hv0 : v.val = 0 := PiLp.ext fun i ↦ congrFun h i
    rw [hv0, norm_zero] at hv_norm; exact zero_ne_one hv_norm
  refine ⟨WithLp.ofLp v.val, hz, ?_⟩
  rw [project_eq_mk_toUnitSphere]; congr 1; apply Subtype.ext
  change NormedSpace.normalize v.val = v.val
  rw [NormedSpace.normalize, hv_norm, inv_one, one_smul]

/-- The projective projection is continuous on $\{z \in \mathbb{H}^{n+1} \mid z \ne 0\}$. -/
@[fun_prop] theorem continuous_project (n : ℕ) :
    Continuous (fun z : {z : Fin (n + 1) → ℍ[ℝ] // z ≠ 0} ↦ project z.val z.property) := by
  have h1 : Continuous (fun z : {z : Fin (n + 1) → ℍ[ℝ] // z ≠ 0} ↦
      (WithLp.toLp 2 z.val : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ[ℝ])) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℍ[ℝ])).comp continuous_subtypeVal
  have h2 : Continuous (fun z : {z : Fin (n + 1) →
    ℍ[ℝ] // z ≠ 0} ↦ toUnitSphere z.val z.property) := by
    have heq : (fun z : {z : Fin (n + 1) → ℍ[ℝ] // z ≠ 0} ↦ toUnitSphere z.val z.property) =
        ⇑(TauCeti.normalizeToSphere _ h1 (fun z ↦ toLp_ne_zero z.property)) :=
      funext fun z ↦ Subtype.ext (TauCeti.coe_normalizeToSphere_apply _ h1 _ z).symm
    rw [heq]; exact (TauCeti.normalizeToSphere _ h1 (fun z ↦ toLp_ne_zero z.property)).continuous
  exact (TauCeti.QuaternionicProjectiveSpace.continuous_mk n).comp h2
@[simp] theorem ratio_project {n : ℕ} (k j : Fin (n + 1)) {z : Fin (n + 1) → ℍ[ℝ]} (hz : z ≠ 0) :
    TauCeti.QuaternionicProjectiveSpace.ratio k j (project z hz) = z j * (z k)⁻¹ := by
  have hn : ‖(WithLp.toLp 2 z : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ[ℝ])‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (toLp_ne_zero hz)
  rw [project_eq_mk_toUnitSphere, TauCeti.QuaternionicProjectiveSpace.ratio_mk]
  simp only [toUnitSphere, NormedSpace.normalize, PiLp.smul_apply, smul_inv₀, smul_mul_assoc,
    mul_smul_comm, smul_smul, inv_inv, mul_inv_cancel₀ hn, one_smul]

end ProjectiveProjection

section SpaceSubsets

/-- The open subset $\mathbf{H}_{\mathbb{H}}^n = \mathbb{P}(V_-)$ of $\mathbb{H}\mathrm{P}^n$. -/
def interiorSet (n : ℕ) : Set (TauCeti.QuaternionicProjectiveSpace n) :=
  {p | ∃ (z : Fin (n + 1) → ℍ[ℝ]) (hz : z ≠ 0), project z hz = p ∧ IsNegative z}

/-- The ideal boundary $\partial\mathbf{H}_{\mathbb{H}}^n = \mathbb{P}(V_0)$ in
$\mathbb{H}\mathrm{P}^n$. -/
def boundarySet (n : ℕ) : Set (TauCeti.QuaternionicProjectiveSpace n) :=
  {p | ∃ (z : Fin (n + 1) → ℍ[ℝ]) (hz : z ≠ 0), project z hz = p ∧ IsNull z}

/-- The closed quaternionic hyperbolic space
$\overline{\mathbf{H}_{\mathbb{H}}^n} = \mathbb{P}(V_- \cup V_0)$. -/
def closureSet (n : ℕ) : Set (TauCeti.QuaternionicProjectiveSpace n) :=
  {p | ∃ (z : Fin (n + 1) → ℍ[ℝ]) (hz : z ≠ 0), project z hz = p ∧ IsNonPos z}

theorem interiorSet_def (n : ℕ) : interiorSet n =
    {p | ∃ (z : Fin (n + 1) → ℍ[ℝ]) (hz : z ≠ 0), project z hz = p ∧ IsNegative z} := (rfl)
theorem boundarySet_def (n : ℕ) : boundarySet n =
    {p | ∃ (z : Fin (n + 1) → ℍ[ℝ]) (hz : z ≠ 0), project z hz = p ∧ IsNull z} := (rfl)
theorem closureSet_def (n : ℕ) : closureSet n =
    {p | ∃ (z : Fin (n + 1) → ℍ[ℝ]) (hz : z ≠ 0), project z hz = p ∧ IsNonPos z} := (rfl)

theorem project_mem_interiorSet_iff {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} (hz : z ≠ 0) :
    project z hz ∈ interiorSet n ↔ IsNegative z := by
  refine ⟨fun ⟨w, hw, heq, hneg⟩ ↦ ?_, fun hneg ↦ ⟨z, hz, rfl, hneg⟩⟩
  obtain ⟨q, hq, rfl⟩ := (project_eq_iff hw hz).mp heq; exact hneg.vecScale hq

theorem project_mem_boundarySet_iff {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} (hz : z ≠ 0) :
    project z hz ∈ boundarySet n ↔ IsNull z := by
  refine ⟨fun ⟨w, hw, heq, hnull⟩ ↦ ?_, fun hnull ↦ ⟨z, hz, rfl, hnull⟩⟩
  obtain ⟨q, hq, rfl⟩ := (project_eq_iff hw hz).mp heq; exact hnull.vecScale hq

theorem project_mem_closureSet_iff {n : ℕ} {z : Fin (n + 1) → ℍ[ℝ]} (hz : z ≠ 0) :
    project z hz ∈ closureSet n ↔ IsNonPos z := by
  refine ⟨fun ⟨w, hw, heq, hnp⟩ ↦ ?_, fun hnp ↦ ⟨z, hz, rfl, hnp⟩⟩
  obtain ⟨q, hq, rfl⟩ := (project_eq_iff hw hz).mp heq; exact hnp.vecScale hq

/-- Inclusion $\mathbf{H}_{\mathbb{H}}^n \subseteq \overline{\mathbf{H}_{\mathbb{H}}^n}$. -/
theorem interiorSet_subset_closureSet (n : ℕ) : interiorSet n ⊆ closureSet n :=
  fun _ ⟨z, hz, hp, hneg⟩ ↦ ⟨z, hz, hp, hneg.isNonPos⟩

/-- Inclusion $\partial\mathbf{H}_{\mathbb{H}}^n \subseteq \overline{\mathbf{H}_{\mathbb{H}}^n}$. -/
theorem boundarySet_subset_closureSet (n : ℕ) : boundarySet n ⊆ closureSet n :=
  fun _ ⟨z, hz, hp, hnull⟩ ↦ ⟨z, hz, hp, hnull.isNonPos⟩

/-- Decomposition $\overline{\mathbf{H}_{\mathbb{H}}^n} =
\mathbf{H}_{\mathbb{H}}^n \cup \partial\mathbf{H}_{\mathbb{H}}^n$. -/
theorem closureSet_eq_union (n : ℕ) : closureSet n = interiorSet n ∪ boundarySet n := by
  ext p; refine ⟨fun ⟨z, hz, hp, hnp⟩ ↦ ?_, fun h ↦ h.elim (interiorSet_subset_closureSet n ·)
    (boundarySet_subset_closureSet n ·)⟩
  exact (isNonPos_iff_isNegative_or_isNull.mp hnp).elim (fun h ↦ Or.inl ⟨z, hz, hp, h⟩)
    fun h ↦ Or.inr ⟨z, hz, hp, h⟩

/-- Disjointness of `interiorSet n` and `boundarySet n`. -/
theorem disjoint_interiorSet_boundarySet (n : ℕ) : Disjoint (interiorSet n) (boundarySet n) := by
  rw [Set.disjoint_left]; rintro p ⟨z, hz, rfl, hneg⟩ hmem
  exact (ne_of_lt hneg) ((project_mem_boundarySet_iff hz).mp hmem).hermQuad_eq_zero

/-- Quaternionic hyperbolic $n$-space $\mathbf{H}_{\mathbb{H}}^n$ as a subspace of
$\mathbb{H}\mathrm{P}^n$. -/
structure Space (n : ℕ) where
  /-- Underlying projective point in $\mathbb{H}\mathrm{P}^n$. -/
  val : TauCeti.QuaternionicProjectiveSpace n
  /-- Membership in the negative cone image $\mathbf{H}_{\mathbb{H}}^n$. -/
  mem : val ∈ interiorSet n

/-- Ideal boundary $\partial\mathbf{H}_{\mathbb{H}}^n$ as a subspace of
$\mathbb{H}\mathrm{P}^n$. -/
structure Boundary (n : ℕ) where
  /-- Underlying projective point in $\mathbb{H}\mathrm{P}^n$. -/
  val : TauCeti.QuaternionicProjectiveSpace n
  /-- Membership in the null cone image $\partial\mathbf{H}_{\mathbb{H}}^n$. -/
  mem : val ∈ boundarySet n

/-- Closed quaternionic hyperbolic $n$-space $\overline{\mathbf{H}_{\mathbb{H}}^n}$ as a
subspace of $\mathbb{H}\mathrm{P}^n$. -/
structure ClosedSpace (n : ℕ) where
  /-- Underlying projective point in $\mathbb{H}\mathrm{P}^n$. -/
  val : TauCeti.QuaternionicProjectiveSpace n
  /-- Membership in $\overline{\mathbf{H}_{\mathbb{H}}^n}$. -/
  mem : val ∈ closureSet n

@[ext] theorem Space.ext {n : ℕ} {p q : Space n} (h : p.val = q.val) : p = q := by
  cases p; cases q; congr
@[ext] theorem Boundary.ext {n : ℕ} {p q : Boundary n} (h : p.val = q.val) : p = q := by
  cases p; cases q; congr
@[ext] theorem ClosedSpace.ext {n : ℕ} {p q : ClosedSpace n} (h : p.val = q.val) : p = q := by
  cases p; cases q; congr

/-- Subspace topology on `Space n` induced by `Space.val`. -/
instance Space.instTopologicalSpace (n : ℕ) : TopologicalSpace (Space n) :=
  TopologicalSpace.induced Space.val inferInstance

/-- `Space n` is Hausdorff as a subspace of $\mathbb{H}\mathrm{P}^n$. -/
instance Space.instT2Space (n : ℕ) : T2Space (Space n) :=
  (IsEmbedding.mk (f := Space.val) ⟨rfl⟩ fun _ _ h ↦ Space.ext h).t2Space

/-- Subspace topology on `Boundary n` induced by `Boundary.val`. -/
instance Boundary.instTopologicalSpace (n : ℕ) : TopologicalSpace (Boundary n) :=
  TopologicalSpace.induced Boundary.val inferInstance

/-- `Boundary n` is Hausdorff as a subspace of $\mathbb{H}\mathrm{P}^n$. -/
instance Boundary.instT2Space (n : ℕ) : T2Space (Boundary n) :=
  (IsEmbedding.mk (f := Boundary.val) ⟨rfl⟩ fun _ _ h ↦ Boundary.ext h).t2Space

/-- Subspace topology on `ClosedSpace n` induced by `ClosedSpace.val`. -/
instance ClosedSpace.instTopologicalSpace (n : ℕ) : TopologicalSpace (ClosedSpace n) :=
  TopologicalSpace.induced ClosedSpace.val inferInstance

/-- `ClosedSpace n` is Hausdorff as a subspace of $\mathbb{H}\mathrm{P}^n$. -/
instance ClosedSpace.instT2Space (n : ℕ) : T2Space (ClosedSpace n) :=
  (IsEmbedding.mk (f := ClosedSpace.val) ⟨rfl⟩ fun _ _ h ↦ ClosedSpace.ext h).t2Space

/-- Construct a point of `Space n` from a negative vector in $\mathbb{H}^{n,1}$. -/
noncomputable def mkSpace {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) (hz : IsNegative z) : Space n :=
  ⟨project z hz.ne_zero, (project_mem_interiorSet_iff hz.ne_zero).mpr hz⟩

/-- Construct a point of `Boundary n` from a null vector in $\mathbb{H}^{n,1}$. -/
noncomputable def mkBoundary {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) (hz : IsNull z) : Boundary n :=
  ⟨project z hz.ne_zero, (project_mem_boundarySet_iff hz.ne_zero).mpr hz⟩

/-- Construct a point of `ClosedSpace n` from a nonpositive vector in $\mathbb{H}^{n,1}$. -/
noncomputable def mkClosedSpace {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) (hz : IsNonPos z) :
    ClosedSpace n := ⟨project z hz.ne_zero, (project_mem_closureSet_iff hz.ne_zero).mpr hz⟩
@[simp] theorem val_mkSpace {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) (hz : IsNegative z) :
    (mkSpace z hz).val = project z hz.ne_zero := (rfl)
@[simp] theorem val_mkBoundary {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) (hz : IsNull z) :
    (mkBoundary z hz).val = project z hz.ne_zero := (rfl)
@[simp] theorem val_mkClosedSpace {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) (hz : IsNonPos z) :
    (mkClosedSpace z hz).val = project z hz.ne_zero := (rfl)

/-- Canonical topological embedding
$\mathbf{H}_{\mathbb{H}}^n \hookrightarrow \overline{\mathbf{H}_{\mathbb{H}}^n}$. -/
def coeInterior {n : ℕ} (p : Space n) : ClosedSpace n :=
  ⟨p.val, interiorSet_subset_closureSet n p.mem⟩

/-- Canonical topological embedding
$\partial\mathbf{H}_{\mathbb{H}}^n \hookrightarrow \overline{\mathbf{H}_{\mathbb{H}}^n}$. -/
def coeBoundary {n : ℕ} (p : Boundary n) : ClosedSpace n :=
  ⟨p.val, boundarySet_subset_closureSet n p.mem⟩
@[simp] theorem val_coeInterior {n : ℕ} (p : Space n) : (coeInterior p).val = p.val := (rfl)
@[simp] theorem val_coeBoundary {n : ℕ} (p : Boundary n) : (coeBoundary p).val = p.val := (rfl)

/-- Injectivity of `coeInterior`. -/
theorem coeInterior_injective (n : ℕ) : Function.Injective (@coeInterior n) :=
  fun _ _ h ↦ Space.ext (congrArg ClosedSpace.val h)

/-- Injectivity of `coeBoundary`. -/
theorem coeBoundary_injective (n : ℕ) : Function.Injective (@coeBoundary n) :=
  fun _ _ h ↦ Boundary.ext (congrArg ClosedSpace.val h)

/-- Interior and boundary points never coincide in `ClosedSpace n`. -/
theorem coeInterior_ne_coeBoundary {n : ℕ} (p : Space n) (q : Boundary n) :
    coeInterior p ≠ coeBoundary q := fun h ↦ by
  have hval : p.val = q.val := congrArg ClosedSpace.val h
  exact Set.disjoint_left.mp (disjoint_interiorSet_boundarySet n) p.mem (hval ▸ q.mem)

/-- The inclusion `coeInterior` is a topological inducing map. -/
theorem isInducing_coeInterior (n : ℕ) : IsInducing (@coeInterior n) :=
  ⟨(induced_compose (f := coeInterior) (g := ClosedSpace.val)).symm⟩

/-- The inclusion `coeBoundary` is a topological inducing map. -/
theorem isInducing_coeBoundary (n : ℕ) : IsInducing (@coeBoundary n) :=
  ⟨(induced_compose (f := coeBoundary) (g := ClosedSpace.val)).symm⟩
@[fun_prop] theorem continuous_coeInterior (n : ℕ) : Continuous (@coeInterior n) :=
  (isInducing_coeInterior n).continuous
@[fun_prop] theorem continuous_coeBoundary (n : ℕ) : Continuous (@coeBoundary n) :=
  (isInducing_coeBoundary n).continuous

/-- Every point of `ClosedSpace n` lies either in `Space n` or in `Boundary n`. -/
theorem eq_coeInterior_or_coeBoundary {n : ℕ} (p : ClosedSpace n) :
    (∃ q : Space n, p = coeInterior q) ∨ (∃ q : Boundary n, p = coeBoundary q) := by
  have hp : p.val ∈ interiorSet n ∪ boundarySet n := by rw [← closureSet_eq_union]; exact p.mem
  exact hp.elim (fun hi ↦ Or.inl ⟨⟨p.val, hi⟩, ClosedSpace.ext rfl⟩)
    fun hb ↦ Or.inr ⟨⟨p.val, hb⟩, ClosedSpace.ext rfl⟩

end SpaceSubsets

section LiftsAndDistinguishedPoints

/-- Predicate asserting that $z \in \mathbb{H}^{n+1} \setminus \{0\}$ is a homogeneous lift of
$p \in \overline{\mathbf{H}_{\mathbb{H}}^n}$. -/
def IsLift {n : ℕ} (p : ClosedSpace n) (z : Fin (n + 1) → ℍ[ℝ]) : Prop :=
  ∃ hz : z ≠ 0, project z hz = p.val

theorem isLift_iff {n : ℕ} {p : ClosedSpace n} {z : Fin (n + 1) → ℍ[ℝ]} :
    IsLift p z ↔ ∃ hz : z ≠ 0, project z hz = p.val := Iff.rfl

/-- Every homogeneous lift is nonzero. -/
theorem IsLift.ne_zero {n : ℕ} {p : ClosedSpace n} {z : Fin (n + 1) → ℍ[ℝ]}
    (h : IsLift p z) : z ≠ 0 := h.1

/-- The projective image of a homogeneous lift of `p` is `p.val`. -/
theorem IsLift.project_eq {n : ℕ} {p : ClosedSpace n} {z : Fin (n + 1) → ℍ[ℝ]}
    (h : IsLift p z) : project z h.ne_zero = p.val := h.2

/-- Every point of $\overline{\mathbf{H}_{\mathbb{H}}^n}$ admits a homogeneous lift. -/
theorem exists_isLift {n : ℕ} (p : ClosedSpace n) : ∃ z, IsLift p z := by
  obtain ⟨z, hz, hp, _⟩ := p.mem; exact ⟨z, hz, hp⟩

/-- Any two homogeneous lifts of the same point differ by a nonzero right quaternion factor. -/
theorem IsLift.eq_vecScale {n : ℕ} {p : ClosedSpace n} {z w : Fin (n + 1) → ℍ[ℝ]}
    (hz : IsLift p z) (hw : IsLift p w) : ∃ q : ℍ[ℝ], q ≠ 0 ∧ w = vecScale z q :=
  (project_eq_iff hz.ne_zero hw.ne_zero).mp (hz.project_eq.trans hw.project_eq.symm)

/-- Right scaling of a lift by a nonzero quaternion remains a lift of the same point. -/
theorem IsLift.vecScale {n : ℕ} {p : ClosedSpace n} {z : Fin (n + 1) → ℍ[ℝ]}
    (hz : IsLift p z) {q : ℍ[ℝ]} (hq : q ≠ 0) : IsLift p (vecScale z q) :=
  ⟨by simp [hz.ne_zero, hq], (project_vecScale hz.ne_zero hq).trans hz.project_eq⟩

/-- Every lift of a point in `ClosedSpace n` lies in the nonpositive cone. -/
theorem IsLift.isNonPos {n : ℕ} {p : ClosedSpace n} {z : Fin (n + 1) → ℍ[ℝ]}
    (hz : IsLift p z) : IsNonPos z :=
  (project_mem_closureSet_iff hz.ne_zero).mp (hz.project_eq.symm ▸ p.mem)

/-- Every lift of an interior point lies in the negative cone. -/
theorem IsLift.isNegative_of_interior {n : ℕ} {p : Space n} {z : Fin (n + 1) → ℍ[ℝ]}
    (hz : IsLift (coeInterior p) z) : IsNegative z :=
  (project_mem_interiorSet_iff hz.ne_zero).mp (hz.project_eq.symm ▸ p.mem)

/-- Every lift of a boundary point lies in the null cone. -/
theorem IsLift.isNull_of_boundary {n : ℕ} {p : Boundary n} {z : Fin (n + 1) → ℍ[ℝ]}
    (hz : IsLift (coeBoundary p) z) : IsNull z :=
  (project_mem_boundarySet_iff hz.ne_zero).mp (hz.project_eq.symm ▸ p.mem)

/-- A vector lifts at most one point of `ClosedSpace n`. -/
theorem IsLift.eq_point {n : ℕ} {p q : ClosedSpace n} {z : Fin (n + 1) → ℍ[ℝ]}
    (hp : IsLift p z) (hq : IsLift q z) : p = q :=
  ClosedSpace.ext (hp.project_eq.symm.trans hq.project_eq)

/-- Standard lift $\hat{\infty} = (-1, 0, \dots, 0)^T$ of the point at infinity. -/
def inftyLift (n : ℕ) : Fin (n + 1) → ℍ[ℝ] := Pi.single 0 (-1)
/-- Standard lift $\hat{o} = (0, \dots, 0, 1)^T$ of the boundary origin $o$. -/
def originLift (n : ℕ) : Fin (n + 1) → ℍ[ℝ] := Pi.single (Fin.last n) 1
/-- Standard lift $(-1, 0, \dots, 0, 1)^T$ of the canonical interior basepoint. -/
def baseLift (n : ℕ) : Fin (n + 1) → ℍ[ℝ] := inftyLift n + originLift n

theorem inftyLift_def (n : ℕ) : inftyLift n = Pi.single 0 (-1) := (rfl)
theorem originLift_def (n : ℕ) : originLift n = Pi.single (Fin.last n) 1 := (rfl)
theorem baseLift_def (n : ℕ) : baseLift n = inftyLift n + originLift n := (rfl)
@[simp] theorem inftyLift_zero (n : ℕ) : inftyLift n 0 = -1 := by simp [inftyLift]
@[simp] theorem inftyLift_of_ne_zero {n : ℕ} {i : Fin (n + 1)} (hi : i ≠ 0) :
    inftyLift n i = 0 := by simp [inftyLift, hi]
@[simp] theorem originLift_last (n : ℕ) : originLift n (Fin.last n) = 1 := by simp [originLift]
@[simp] theorem originLift_of_ne_last {n : ℕ} {i : Fin (n + 1)} (hi : i ≠ Fin.last n) :
    originLift n i = 0 := by simp [originLift, hi]

/-- The lift `inftyLift n` is nonzero. -/
theorem inftyLift_ne_zero (n : ℕ) : inftyLift n ≠ 0 := fun h ↦ by
  have := congrFun h 0; simp at this

/-- The lift `originLift n` is nonzero. -/
theorem originLift_ne_zero (n : ℕ) : originLift n ≠ 0 := fun h ↦ by
  have := congrFun h (Fin.last n); simp at this

/-- For $n \ge 1$, `inftyLift n` is a null vector. -/
theorem isNull_inftyLift {n : ℕ} (hn : 1 ≤ n) : IsNull (inftyLift n) := by
  refine ⟨inftyLift_ne_zero n, ?_⟩
  rw [hermQuad_eq hn, inftyLift_of_ne_zero (fin_last_ne_zero hn), mul_zero, Quaternion.re_zero,
    mul_zero, zero_add]
  exact Finset.sum_eq_zero fun i hi ↦ by
    rw [inftyLift_of_ne_zero (mem_midFinset_iff.mp hi).1, norm_zero, zero_pow two_ne_zero]

/-- For $n \ge 1$, `originLift n` is a null vector. -/
theorem isNull_originLift {n : ℕ} (hn : 1 ≤ n) : IsNull (originLift n) := by
  refine ⟨originLift_ne_zero n, ?_⟩
  rw [hermQuad_eq hn, originLift_of_ne_last (fin_zero_ne_last hn), star_zero, zero_mul,
    Quaternion.re_zero, mul_zero, zero_add]
  exact Finset.sum_eq_zero fun i hi ↦ by
    rw [originLift_of_ne_last (mem_midFinset_iff.mp hi).2, norm_zero, zero_pow two_ne_zero]
@[simp] theorem hermForm_inftyLift_originLift {n : ℕ} (hn : 1 ≤ n) :
    hermForm (inftyLift n) (originLift n) = -1 := by
  rw [hermForm_eq hn, originLift_of_ne_last (fin_zero_ne_last hn), star_zero, zero_mul, zero_add,
    Finset.sum_eq_zero fun i hi ↦ by
      rw [inftyLift_of_ne_zero (mem_midFinset_iff.mp hi).1, mul_zero],
    zero_add, originLift_last, star_one, one_mul, inftyLift_zero]
@[simp] theorem hermForm_originLift_inftyLift {n : ℕ} (hn : 1 ≤ n) :
    hermForm (originLift n) (inftyLift n) = -1 := by
  rw [hermForm_conj_symm, hermForm_inftyLift_originLift hn, star_neg, star_one]
@[simp] theorem hermQuad_baseLift {n : ℕ} (hn : 1 ≤ n) : hermQuad (baseLift n) = -2 := by
  rw [baseLift_def, hermQuad_add, (isNull_inftyLift hn).hermQuad_eq_zero,
    (isNull_originLift hn).hermQuad_eq_zero, hermForm_inftyLift_originLift hn]; norm_num

/-- For $n \ge 1$, `baseLift n` lies in the negative cone. -/
theorem isNegative_baseLift {n : ℕ} (hn : 1 ≤ n) : IsNegative (baseLift n) := by
  rw [isNegative_iff, hermQuad_baseLift hn]; norm_num

/-- The point at infinity $\infty \in \partial\mathbf{H}_{\mathbb{H}}^n$. -/
noncomputable def inftyPoint {n : ℕ} (hn : 1 ≤ n) : Boundary n :=
  mkBoundary (inftyLift n) (isNull_inftyLift hn)

/-- The finite origin $o \in \partial\mathbf{H}_{\mathbb{H}}^n$. -/
noncomputable def originPoint {n : ℕ} (hn : 1 ≤ n) : Boundary n :=
  mkBoundary (originLift n) (isNull_originLift hn)

/-- The canonical interior basepoint
$\mathbb{P}(-1, 0, \dots, 0, 1) \in \mathbf{H}_{\mathbb{H}}^n$. -/
noncomputable def basePoint {n : ℕ} (hn : 1 ≤ n) : Space n :=
  mkSpace (baseLift n) (isNegative_baseLift hn)

/-- The boundary points $\infty$ and $o$ are distinct for $n \ge 1$. -/
theorem inftyPoint_ne_originPoint {n : ℕ} (hn : 1 ≤ n) : inftyPoint hn ≠ originPoint hn := by
  intro h
  obtain ⟨q, _, hq⟩ := (project_eq_iff (inftyLift_ne_zero n) (originLift_ne_zero n)).mp
    (congrArg Boundary.val h)
  have hlast := congrFun hq (Fin.last n)
  rw [originLift_last, vecScale_apply, inftyLift_of_ne_zero (fin_last_ne_zero hn), zero_mul]
    at hlast
  exact one_ne_zero hlast

/-- A nonpositive lift has vanishing last coordinate iff it lifts $\infty$. -/
theorem isLift_iff_last_eq_zero {n : ℕ} (hn : 1 ≤ n) {z : Fin (n + 1) → ℍ[ℝ]}
    (hz : IsNonPos z) : IsLift (coeBoundary (inftyPoint hn)) z ↔ z (Fin.last n) = 0 := by
  refine ⟨fun hlift ↦ ?_, fun hlast ↦ ?_⟩
  · obtain ⟨q, _, hq⟩ := IsLift.eq_vecScale ⟨inftyLift_ne_zero n, rfl⟩ hlift
    rw [hq, vecScale_apply, inftyLift_of_ne_zero (fin_last_ne_zero hn), zero_mul]
  · have hmid_zero := mid_eq_zero_of_nonpos_of_last_eq_zero hn hz.hermQuad_nonpos hlast
    have hz0 := zero_ne_zero_of_nonpos_of_last_eq_zero hn hz hlast
    refine ⟨hz.ne_zero, ?_⟩
    change project z hz.ne_zero = project (inftyLift n) (inftyLift_ne_zero n)
    exact ((project_eq_iff (inftyLift_ne_zero n) hz.ne_zero).mpr
      ⟨-z 0, neg_ne_zero.mpr hz0, fun_ext_zero_last_mid (by simp)
        (by simp [hlast, fin_last_ne_zero hn]) (fun i hi ↦ by
          simp [(mem_midFinset_iff.mp hi).1, hmid_zero i hi])⟩).symm

/-- Every lift of $p \in \overline{\mathbf{H}_{\mathbb{H}}^n} \setminus \{\infty\}$ has nonzero
last coordinate. -/
theorem last_ne_zero_of_isLift_ne_infty {n : ℕ} (hn : 1 ≤ n) {p : ClosedSpace n}
    (hp : p ≠ coeBoundary (inftyPoint hn)) {z : Fin (n + 1) → ℍ[ℝ]} (hz : IsLift p z) :
    z (Fin.last n) ≠ 0 := fun hlast ↦
  hp (hz.eq_point ((isLift_iff_last_eq_zero hn hz.isNonPos).mpr hlast))

/-- Canonical standard lift $\hat{p} \in \mathbb{H}^{n,1}$ of
$p \in \overline{\mathbf{H}_{\mathbb{H}}^n}$. -/
noncomputable def stdLift {n : ℕ} (hn : 1 ≤ n) (p : ClosedSpace n) : Fin (n + 1) → ℍ[ℝ] := by
  classical
  exact if p = coeBoundary (inftyPoint hn) then inftyLift n
    else fun i ↦ TauCeti.QuaternionicProjectiveSpace.ratio (Fin.last n) i p.val

/-- The standard lift `stdLift hn p` is indeed a lift of `p`. -/
theorem isLift_stdLift {n : ℕ} (hn : 1 ≤ n) (p : ClosedSpace n) : IsLift p (stdLift hn p) := by
  classical
  by_cases hp : p = coeBoundary (inftyPoint hn)
  · subst hp; simp only [stdLift, ↓reduceIte]; exact ⟨inftyLift_ne_zero n, rfl⟩
  · simp only [stdLift, hp, ↓reduceIte]
    obtain ⟨z, hz⟩ := exists_isLift p
    have heq : (fun i ↦ TauCeti.QuaternionicProjectiveSpace.ratio (Fin.last n) i p.val) =
        vecScale z (z (Fin.last n))⁻¹ :=
      funext fun i ↦ by rw [← hz.project_eq, ratio_project, vecScale_apply]
    rw [heq]; exact hz.vecScale (inv_ne_zero (last_ne_zero_of_isLift_ne_infty hn hp hz))
@[simp] theorem stdLift_infty {n : ℕ} (hn : 1 ≤ n) :
    stdLift hn (coeBoundary (inftyPoint hn)) = inftyLift n := by classical simp [stdLift]
@[simp] theorem stdLift_last_eq_one_of_ne_infty {n : ℕ} (hn : 1 ≤ n) {p : ClosedSpace n}
    (hp : p ≠ coeBoundary (inftyPoint hn)) : stdLift hn p (Fin.last n) = 1 := by
  classical
  simp only [stdLift, hp, ↓reduceIte]
  obtain ⟨z, hz⟩ := exists_isLift p
  rw [← hz.project_eq, ratio_project, mul_inv_cancel₀ (last_ne_zero_of_isLift_ne_infty hn hp hz)]
@[simp] theorem stdLift_last_of_interior {n : ℕ} (hn : 1 ≤ n) (p : Space n) :
    stdLift hn (coeInterior p) (Fin.last n) = 1 :=
  stdLift_last_eq_one_of_ne_infty hn (coeInterior_ne_coeBoundary p (inftyPoint hn))

/-- Uniqueness of the normalized lift: any lift $z$ of $p \ne \infty$ with $z_n = 1$ equals
`stdLift hn p`. -/
theorem eq_stdLift_of_isLift_of_last_eq_one {n : ℕ} (hn : 1 ≤ n) {p : ClosedSpace n}
    {z : Fin (n + 1) → ℍ[ℝ]} (hz : IsLift p z) (hlast : z (Fin.last n) = 1) :
    z = stdLift hn p := by
  have hp : p ≠ coeBoundary (inftyPoint hn) := fun h ↦ one_ne_zero
    (hlast.symm.trans ((isLift_iff_last_eq_zero hn hz.isNonPos).mp (h ▸ hz)))
  obtain ⟨q, _, hq⟩ := IsLift.eq_vecScale (isLift_stdLift hn p) hz
  have hq1 : q = 1 := by
    have := congrFun hq (Fin.last n)
    rw [hlast, vecScale_apply, stdLift_last_eq_one_of_ne_infty hn hp, one_mul] at this
    exact this.symm
  rw [hq, hq1, vecScale_one]
@[simp] theorem stdLift_origin {n : ℕ} (hn : 1 ≤ n) :
    stdLift hn (coeBoundary (originPoint hn)) = originLift n :=
  (eq_stdLift_of_isLift_of_last_eq_one hn ⟨originLift_ne_zero n, rfl⟩ (originLift_last n)).symm
@[simp] theorem stdLift_base {n : ℕ} (hn : 1 ≤ n) :
    stdLift hn (coeInterior (basePoint hn)) = baseLift n :=
  (eq_stdLift_of_isLift_of_last_eq_one hn ⟨(isNegative_baseLift hn).ne_zero, rfl⟩ (by
    simp [baseLift, inftyLift_of_ne_zero (fin_last_ne_zero hn)])).symm

/-- Affine Siegel coordinates $(z_0, \dots, z_{n-1}) \in \mathbb{H}^n$ of
$p \in \overline{\mathbf{H}_{\mathbb{H}}^n}$. -/
noncomputable def siegelCoord {n : ℕ} (hn : 1 ≤ n) (p : ClosedSpace n) : Fin n → ℍ[ℝ] :=
  fun i ↦ stdLift hn p i.castSucc

theorem siegelCoord_def {n : ℕ} (hn : 1 ≤ n) (p : ClosedSpace n) :
    siegelCoord hn p = fun i ↦ stdLift hn p i.castSucc := (rfl)
@[simp] theorem siegelCoord_apply {n : ℕ} (hn : 1 ≤ n) (p : ClosedSpace n) (i : Fin n) :
    siegelCoord hn p i = stdLift hn p i.castSucc := (rfl)

/-- For $p \ne \infty$, `stdLift hn p` is determined by `siegelCoord hn p` and last
coordinate $1$. -/
theorem stdLift_eq_finSnoc_siegelCoord {n : ℕ} (hn : 1 ≤ n) {p : ClosedSpace n}
    (hp : p ≠ coeBoundary (inftyPoint hn)) : stdLift hn p = Fin.snoc (siegelCoord hn p) 1 :=
  funext fun i ↦ Fin.lastCases (by rw [stdLift_last_eq_one_of_ne_infty hn hp, Fin.snoc_last])
    (fun j ↦ by rw [Fin.snoc_castSucc, siegelCoord_apply]) i

/-- Two finite points of $\overline{\mathbf{H}_{\mathbb{H}}^n}$ agree iff their Siegel coordinates
agree. -/
theorem eq_of_siegelCoord_eq {n : ℕ} (hn : 1 ≤ n) {p q : ClosedSpace n}
    (hp : p ≠ coeBoundary (inftyPoint hn)) (hq : q ≠ coeBoundary (inftyPoint hn))
    (h : siegelCoord hn p = siegelCoord hn q) : p = q := by
  have hlift : stdLift hn p = stdLift hn q := by
    rw [stdLift_eq_finSnoc_siegelCoord hn hp, stdLift_eq_finSnoc_siegelCoord hn hq, h]
  exact (isLift_stdLift hn p).eq_point (hlift ▸ isLift_stdLift hn q)

/-- Siegel quadratic formula for finite points. -/
theorem hermQuad_stdLift_eq {n : ℕ} (hn : 1 ≤ n) {p : ClosedSpace n}
    (hp : p ≠ coeBoundary (inftyPoint hn)) :
    hermQuad (stdLift hn p) =
      2 * (stdLift hn p 0).re + ∑ k : Fin (n - 1), ‖stdLift hn p (midIdx k)‖ ^ 2 := by
  rw [hermQuad_eq_fin hn, stdLift_last_eq_one_of_ne_infty hn hp, mul_one, Quaternion.re_star]

end LiftsAndDistinguishedPoints

section SignatureAndCauchySchwarz

private lemma eq_zero_of_sum_nonneg_six {a b c d e f : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hsum : a + b + c + d + e + f = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 :=
  ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
private lemma eq_of_normalized_orth_sum {n : ℕ} (hn : 1 ≤ n) {u v : Fin (n + 1) → ℍ[ℝ]}
    (hu_last : u (Fin.last n) = 1) (hv_last : v (Fin.last n) = 1)
    (hmid_eq : ∀ k : Fin (n - 1), u (midIdx k) = v (midIdx k))
    (hre : (u 0).re = (v 0).re)
    (himI : (hermForm u v).imI = 0) (himJ : (hermForm u v).imJ = 0)
    (himK : (hermForm u v).imK = 0) : u = v := by
  have hM : ∑ k : Fin (n - 1), star (v (midIdx k)) * u (midIdx k) =
      ((∑ k : Fin (n - 1), ‖u (midIdx k)‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
    rw [q_coe_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hmid_eq k, q_star_mul_self]
  rw [hermForm_eq_fin hn, hu_last, hv_last, mul_one, star_one, one_mul, hM] at himI himJ himK
  simp only [Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe, add_zero] at himI himJ himK
  exact fun_ext_zero_last_midIdx
    (QuaternionAlgebra.ext hre (by linarith) (by linarith) (by linarith))
    (hu_last.trans hv_last.symm) hmid_eq
private lemma reversed_cauchy_schwarz_normalized {n : ℕ} (hn : 1 ≤ n)
    {u v : Fin (n + 1) → ℍ[ℝ]} (hu_last : u (Fin.last n) = 1) (hv_last : v (Fin.last n) = 1)
    (hu : IsNegative u) (hv : IsNegative v) :
    hermQuad u * hermQuad v ≤ ‖hermForm u v‖ ^ 2 ∧
      (hermQuad u * hermQuad v = ‖hermForm u v‖ ^ 2 → u = v) := by
  set α : ℝ := -2 * (u 0).re - ∑ k : Fin (n - 1), ‖u (midIdx k)‖ ^ 2
  set β : ℝ := -2 * (v 0).re - ∑ k : Fin (n - 1), ‖v (midIdx k)‖ ^ 2
  have hqu : hermQuad u = -α := by
    rw [hermQuad_eq_fin hn, hu_last, mul_one, Quaternion.re_star]; dsimp [α]; ring
  have hqv : hermQuad v = -β := by
    rw [hermQuad_eq_fin hn, hv_last, mul_one, Quaternion.re_star]; dsimp [β]; ring
  have hα : 0 < α := by rw [isNegative_iff, hqu] at hu; linarith
  have hβ : 0 < β := by rw [isNegative_iff, hqv] at hv; linarith
  set Su : ℝ := ∑ k : Fin (n - 1), ‖u (midIdx k)‖ ^ 2
  set Sv : ℝ := ∑ k : Fin (n - 1), ‖v (midIdx k)‖ ^ 2
  set M : ℍ[ℝ] := ∑ k : Fin (n - 1), star (v (midIdx k)) * u (midIdx k)
  set D : ℝ := ∑ k : Fin (n - 1), ‖u (midIdx k) - v (midIdx k)‖ ^ 2
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hre_form : (hermForm u v).re = (v 0).re + M.re + (u 0).re := by
    rw [hermForm_eq_fin hn, hu_last, hv_last, mul_one, star_one, one_mul,
      Quaternion.re_add, Quaternion.re_add, Quaternion.re_star]
  have hdiff_mid : D = Su + Sv - 2 * M.re := by
    dsimp only [D, Su, Sv, M]; rw [mid_diff_sum_eq, q_re_sum]
  have hre_neg : -(hermForm u v).re = (α + β + D) / 2 := by
    have h1 : 2 * (u 0).re = -(α + Su) := by dsimp [α, Su]; ring
    have h2 : 2 * (v 0).re = -(β + Sv) := by dsimp [β, Sv]; ring
    linarith [hre_form, hdiff_mid]
  have hre_sq : (hermForm u v).re ^ 2 =
      α * β + ((α - β) / 2) ^ 2 + D * (α + β) / 2 + D ^ 2 / 4 := by
    rw [show (hermForm u v).re ^ 2 = (-(hermForm u v).re) ^ 2 by ring, hre_neg]; ring
  have hdiff_eq : ‖hermForm u v‖ ^ 2 - hermQuad u * hermQuad v =
      ((α - β) / 2) ^ 2 + D * (α + β) / 2 + D ^ 2 / 4 +
        (hermForm u v).imI ^ 2 + (hermForm u v).imJ ^ 2 + (hermForm u v).imK ^ 2 := by
    rw [hqu, hqv, neg_mul_neg, q_norm_sq_eq, hre_sq]; ring
  have hDa : 0 ≤ D * (α + β) / 2 := div_nonneg (mul_nonneg hD_nn (add_pos hα hβ).le) zero_le_two
  have hD2 : 0 ≤ D ^ 2 / 4 := div_nonneg (sq_nonneg D) (by norm_num)
  refine ⟨by linarith [sq_nonneg ((α - β) / 2), hDa, hD2, sq_nonneg (hermForm u v).imI,
    sq_nonneg (hermForm u v).imJ, sq_nonneg (hermForm u v).imK], fun heq ↦ ?_⟩
  obtain ⟨h1, _, h3, h4, h5, h6⟩ := eq_zero_of_sum_nonneg_six
    (sq_nonneg ((α - β) / 2)) hDa hD2 (sq_nonneg (hermForm u v).imI)
    (sq_nonneg (hermForm u v).imJ) (sq_nonneg (hermForm u v).imK) (by linarith)
  have hαβ : α = β := by linarith [sq_eq_zero_iff.mp h1]
  have hD0 : D = 0 := sq_eq_zero_iff.mp (by linarith)
  have hmid_eq : ∀ k : Fin (n - 1), u (midIdx k) = v (midIdx k) := fun k ↦
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hD0 k (Finset.mem_univ k))))
  have hSu_eq_Sv : Su = Sv := Finset.sum_congr rfl fun k _ ↦ by rw [hmid_eq k]
  have hre0 : (u 0).re = (v 0).re := by
    have h1' : -2 * (u 0).re - Su = -2 * (v 0).re - Sv := hαβ
    linarith
  exact eq_of_normalized_orth_sum hn hu_last hv_last hmid_eq hre0
    (sq_eq_zero_iff.mp h4) (sq_eq_zero_iff.mp h5) (sq_eq_zero_iff.mp h6)

/-- Reversed quaternionic Cauchy–Schwarz inequality on the negative cone $V_-$ ($n \ge 1$):
$\langle z, z\rangle \langle w, w\rangle \le \|\langle z, w\rangle\|^2$, with equality iff $w$ is a
right quaternion multiple of $z$. -/
theorem reversed_cauchy_schwarz {n : ℕ} (hn : 1 ≤ n) {z w : Fin (n + 1) → ℍ[ℝ]}
    (hz : IsNegative z) (hw : IsNegative w) :
    hermQuad z * hermQuad w ≤ ‖hermForm z w‖ ^ 2 ∧
      (hermQuad z * hermQuad w = ‖hermForm z w‖ ^ 2 ↔ ∃ q : ℍ[ℝ], w = vecScale z q) := by
  have hz_last : z (Fin.last n) ≠ 0 := last_ne_zero_of_isNegative hn hz
  have hw_last : w (Fin.last n) ≠ 0 := last_ne_zero_of_isNegative hn hw
  set a : ℍ[ℝ] := (z (Fin.last n))⁻¹
  set b : ℍ[ℝ] := (w (Fin.last n))⁻¹
  have ha : a ≠ 0 := inv_ne_zero hz_last
  have hb : b ≠ 0 := inv_ne_zero hw_last
  set u := vecScale z a
  set v := vecScale w b
  obtain ⟨hle, heq_imp⟩ := reversed_cauchy_schwarz_normalized hn
    (mul_inv_cancel₀ hz_last) (mul_inv_cancel₀ hw_last) (hz.vecScale ha) (hw.vecScale hb)
  have hscale_lhs : hermQuad u * hermQuad v =
      (‖a‖ ^ 2 * ‖b‖ ^ 2) * (hermQuad z * hermQuad w) := by
    dsimp only [u, v]; rw [hermQuad_vecScale, hermQuad_vecScale]; ring
  have hscale_rhs : ‖hermForm u v‖ ^ 2 = (‖a‖ ^ 2 * ‖b‖ ^ 2) * ‖hermForm z w‖ ^ 2 := by
    dsimp only [u, v]
    rw [hermForm_vecScale_left, hermForm_vecScale_right, norm_mul, norm_mul, norm_star]; ring
  have hab_pos : 0 < ‖a‖ ^ 2 * ‖b‖ ^ 2 :=
    mul_pos (sq_pos_of_pos (norm_pos_iff.mpr ha)) (sq_pos_of_pos (norm_pos_iff.mpr hb))
  rw [hscale_lhs, hscale_rhs] at hle heq_imp
  refine ⟨le_of_mul_le_mul_left hle hab_pos, ⟨fun heq ↦ ?_, ?_⟩⟩
  · refine ⟨a * b⁻¹, ?_⟩
    rw [← vecScale_mul]; change w = vecScale u b⁻¹
    have huv : u = v := heq_imp (by rw [heq])
    rw [huv]; dsimp only [v]; rw [vecScale_mul, mul_inv_cancel₀ hb, vecScale_one]
  · rintro ⟨q, rfl⟩
    rw [hermQuad_vecScale, hermForm_vecScale_right, hermForm_self_eq_coe, norm_mul, norm_star,
      Quaternion.norm_coe, Real.norm_eq_abs, mul_pow, sq_abs]; ring

/-- Signature-$(n, 1)$ orthogonality: if $z \in V_-$ and $w \ne 0$ satisfies
$\langle z, w\rangle = 0$, then $\langle w, w\rangle > 0$. -/
theorem hermQuad_pos_of_hermForm_eq_zero {n : ℕ} (hn : 1 ≤ n) {z w : Fin (n + 1) → ℍ[ℝ]}
    (hz : IsNegative z) (hw : w ≠ 0) (horth : hermForm z w = 0) : 0 < hermQuad w := by
  by_contra hle; push Not at hle
  have hz_last : z (Fin.last n) ≠ 0 := last_ne_zero_of_isNegative hn hz
  by_cases hw_last : w (Fin.last n) = 0
  · exact hz_last (last_eq_zero_of_orth_nonpos_last_eq_zero hn ⟨hw, hle⟩ hw_last horth)
  · set u := vecScale z (z (Fin.last n))⁻¹
    set v := vecScale w (w (Fin.last n))⁻¹
    have hu_last : u (Fin.last n) = 1 := mul_inv_cancel₀ hz_last
    have hv_last : v (Fin.last n) = 1 := mul_inv_cancel₀ hw_last
    have hu : IsNegative u := hz.vecScale (inv_ne_zero hz_last)
    have hv_le : hermQuad v ≤ 0 := by
      dsimp only [v]; rw [hermQuad_vecScale]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle
    have hre_form : (hermForm u v).re = 0 := by simp [u, v, horth]
    rw [hermForm_eq_fin hn, hu_last, hv_last, mul_one, star_one, one_mul, Quaternion.re_add,
      Quaternion.re_add, Quaternion.re_star, q_re_sum] at hre_form
    rw [isNegative_iff, hermQuad_eq_fin hn, hu_last, mul_one, Quaternion.re_star] at hu
    rw [hermQuad_eq_fin hn, hv_last, mul_one, Quaternion.re_star] at hv_le
    have hnn := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦
      sq_nonneg ‖u (midIdx k) - v (midIdx k)‖
    linarith [hnn, mid_diff_sum_eq u v]

/-- Nonvanishing of the Hermitian pairing on distinct nonpositive lines ($n \ge 1$). -/
theorem hermForm_ne_zero_of_isNonPos {n : ℕ} (hn : 1 ≤ n) {z w : Fin (n + 1) → ℍ[ℝ]}
    (hz : IsNonPos z) (hw : IsNonPos w) (hne : ¬ ∃ q : ℍ[ℝ], w = vecScale z q) :
    hermForm z w ≠ 0 := by
  intro horth
  rcases isNonPos_iff_isNegative_or_isNull.mp hz with hz_neg | hz_null
  · exact not_lt_of_ge hw.hermQuad_nonpos
      (hermQuad_pos_of_hermForm_eq_zero hn hz_neg hw.ne_zero horth)
  · rcases isNonPos_iff_isNegative_or_isNull.mp hw with hw_neg | hw_null
    · exact not_lt_of_ge hz.hermQuad_nonpos (hermQuad_pos_of_hermForm_eq_zero hn hw_neg hz.ne_zero
        (by rw [hermForm_conj_symm, horth, star_zero]))
    · by_cases hz_last : z (Fin.last n) = 0
      · have hw_last : w (Fin.last n) = 0 := last_eq_zero_of_orth_nonpos_last_eq_zero hn hz hz_last
          (by rw [hermForm_conj_symm, horth, star_zero])
        have hz_mid := mid_eq_zero_of_nonpos_of_last_eq_zero hn hz.hermQuad_nonpos hz_last
        have hw_mid := mid_eq_zero_of_nonpos_of_last_eq_zero hn hw.hermQuad_nonpos hw_last
        have hz0 := zero_ne_zero_of_nonpos_of_last_eq_zero hn hz hz_last
        exact hne ⟨(z 0)⁻¹ * w 0, fun_ext_zero_last_mid
          (by simp [vecScale_apply, ← mul_assoc, mul_inv_cancel₀ hz0])
          (by simp [vecScale_apply, hz_last, hw_last])
          (fun i hi ↦ by simp [vecScale_apply, hz_mid i hi, hw_mid i hi])⟩
      · by_cases hw_last : w (Fin.last n) = 0
        · exact hz_last (last_eq_zero_of_orth_nonpos_last_eq_zero hn hw hw_last horth)
        · set u := vecScale z (z (Fin.last n))⁻¹
          set v := vecScale w (w (Fin.last n))⁻¹
          have hu_last : u (Fin.last n) = 1 := mul_inv_cancel₀ hz_last
          have hv_last : v (Fin.last n) = 1 := mul_inv_cancel₀ hw_last
          have hqu : hermQuad u = 0 := by
            dsimp only [u]; rw [hermQuad_vecScale, hz_null.hermQuad_eq_zero, mul_zero]
          have hqv : hermQuad v = 0 := by
            dsimp only [v]; rw [hermQuad_vecScale, hw_null.hermQuad_eq_zero, mul_zero]
          have huv : hermForm u v = 0 := by simp [u, v, horth]
          have hre_form : (hermForm u v).re = 0 := by rw [huv, Quaternion.re_zero]
          rw [hermForm_eq_fin hn, hu_last, hv_last, mul_one, star_one, one_mul, Quaternion.re_add,
            Quaternion.re_add, Quaternion.re_star, q_re_sum] at hre_form
          rw [hermQuad_eq_fin hn, hu_last, mul_one, Quaternion.re_star] at hqu
          rw [hermQuad_eq_fin hn, hv_last, mul_one, Quaternion.re_star] at hqv
          have hdiff : ∑ k : Fin (n - 1), ‖u (midIdx k) - v (midIdx k)‖ ^ 2 = 0 := by
            rw [mid_diff_sum_eq]; linarith
          have hmid_eq : ∀ k : Fin (n - 1), u (midIdx k) = v (midIdx k) := fun k ↦
            sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
              ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hdiff k
                (Finset.mem_univ k))))
          have hu0_re : (u 0).re = (v 0).re := by
            have hsum_eq : ∑ k : Fin (n - 1), ‖u (midIdx k)‖ ^ 2 =
                ∑ k : Fin (n - 1), ‖v (midIdx k)‖ ^ 2 :=
              Finset.sum_congr rfl fun k _ ↦ by rw [hmid_eq k]
            linarith
          have huv_eq : u = v := eq_of_normalized_orth_sum hn hu_last hv_last hmid_eq hu0_re
            (by rw [huv, Quaternion.imI_zero]) (by rw [huv, Quaternion.imJ_zero])
            (by rw [huv, Quaternion.imK_zero])
          apply hne; refine ⟨(z (Fin.last n))⁻¹ * w (Fin.last n), ?_⟩
          rw [← vecScale_mul]; change w = vecScale u (w (Fin.last n))
          rw [huv_eq]; dsimp only [v]; rw [vecScale_mul, inv_mul_cancel₀ hw_last, vecScale_one]

/-- Distinct points in $\overline{\mathbf{H}_{\mathbb{H}}^n}$ have nonvanishing Hermitian pairing
on any homogeneous lifts. -/
theorem hermForm_ne_zero_of_ne {n : ℕ} (hn : 1 ≤ n) {p q : ClosedSpace n} (hpq : p ≠ q)
    {z w : Fin (n + 1) → ℍ[ℝ]} (hz : IsLift p z) (hw : IsLift q w) : hermForm z w ≠ 0 := by
  refine hermForm_ne_zero_of_isNonPos hn hz.isNonPos hw.isNonPos ?_
  rintro ⟨c, hc⟩
  have hc0 : c ≠ 0 := fun h0 ↦ hw.ne_zero (by rw [hc, h0, vecScale_zero])
  exact hpq ((hc ▸ hz.vecScale hc0 : IsLift p w).eq_point hw)

end SignatureAndCauchySchwarz

section BergmanMetric

private lemma bergmanRatio_ge_one {n : ℕ} (hn : 1 ≤ n) {z w : Fin (n + 1) → ℍ[ℝ]}
    (hz : IsNegative z) (hw : IsNegative w) :
    1 ≤ ‖hermForm z w‖ / Real.sqrt (hermQuad z * hermQuad w) := by
  rw [one_le_div (Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg hz hw))]
  exact (Real.sqrt_le_sqrt (reversed_cauchy_schwarz hn hz hw).1).trans_eq
    (Real.sqrt_sq (norm_nonneg _))
private lemma bergmanRatio_independent_of_lift {n : ℕ} {p q : Space n}
    {z₁ z₂ w₁ w₂ : Fin (n + 1) → ℍ[ℝ]}
    (hz₁ : IsLift (coeInterior p) z₁) (hz₂ : IsLift (coeInterior p) z₂)
    (hw₁ : IsLift (coeInterior q) w₁) (hw₂ : IsLift (coeInterior q) w₂) :
    ‖hermForm z₁ w₁‖ / Real.sqrt (hermQuad z₁ * hermQuad w₁) =
      ‖hermForm z₂ w₂‖ / Real.sqrt (hermQuad z₂ * hermQuad w₂) := by
  obtain ⟨a, ha, rfl⟩ := hz₁.eq_vecScale hz₂
  obtain ⟨b, hb, rfl⟩ := hw₁.eq_vecScale hw₂
  have hab : 0 < ‖a‖ * ‖b‖ := mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)
  rw [hermForm_vecScale_left, hermForm_vecScale_right, norm_mul, norm_mul, norm_star,
    hermQuad_vecScale, hermQuad_vecScale,
    show ‖a‖ ^ 2 * hermQuad z₁ * (‖b‖ ^ 2 * hermQuad w₁) =
      (‖a‖ * ‖b‖) ^ 2 * (hermQuad z₁ * hermQuad w₁) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hab.le,
    show ‖b‖ * ‖hermForm z₁ w₁‖ * ‖a‖ = (‖a‖ * ‖b‖) * ‖hermForm z₁ w₁‖ by ring,
    mul_div_mul_left _ _ hab.ne']

/-- The Bergman metric distance $\rho(p, q)$ on $\mathbf{H}_{\mathbb{H}}^n$ ($n \ge 1$). -/
noncomputable def bergmanDist {n : ℕ} (hn : 1 ≤ n) (p q : Space n) : ℝ :=
  2 * Real.arcosh (‖hermForm (stdLift hn (coeInterior p)) (stdLift hn (coeInterior q))‖ /
    Real.sqrt (hermQuad (stdLift hn (coeInterior p)) * hermQuad (stdLift hn (coeInterior q))))

theorem bergmanDist_def {n : ℕ} (hn : 1 ≤ n) (p q : Space n) : bergmanDist hn p q =
    2 * Real.arcosh (‖hermForm (stdLift hn (coeInterior p)) (stdLift hn (coeInterior q))‖ /
      Real.sqrt (hermQuad (stdLift hn (coeInterior p)) *
        hermQuad (stdLift hn (coeInterior q)))) := (rfl)

/-- Lift-independent formula for $\cosh(\rho(p, q) / 2)$. -/
theorem cosh_half_bergmanDist {n : ℕ} (hn : 1 ≤ n) {p q : Space n}
    {z w : Fin (n + 1) → ℍ[ℝ]} (hz : IsLift (coeInterior p) z) (hw : IsLift (coeInterior q) w) :
    Real.cosh (bergmanDist hn p q / 2) =
      ‖hermForm z w‖ / Real.sqrt (hermQuad z * hermQuad w) := by
  rw [bergmanDist_def, mul_div_cancel_left₀ _ two_ne_zero,
    ← bergmanRatio_independent_of_lift hz (isLift_stdLift hn (coeInterior p))
      hw (isLift_stdLift hn (coeInterior q))]
  exact Real.cosh_arcosh
    (bergmanRatio_ge_one hn hz.isNegative_of_interior hw.isNegative_of_interior)

/-- Lift-independent squared formula for $\cosh^2(\rho(p, q) / 2)$. -/
theorem cosh_half_bergmanDist_sq {n : ℕ} (hn : 1 ≤ n) {p q : Space n}
    {z w : Fin (n + 1) → ℍ[ℝ]} (hz : IsLift (coeInterior p) z) (hw : IsLift (coeInterior q) w) :
    Real.cosh (bergmanDist hn p q / 2) ^ 2 =
      ‖hermForm z w‖ ^ 2 / (hermQuad z * hermQuad w) := by
  rw [cosh_half_bergmanDist hn hz hw, div_pow,
    Real.sq_sqrt (mul_pos_of_neg_of_neg hz.isNegative_of_interior hw.isNegative_of_interior).le]

/-- Nonnegativity of `bergmanDist`. -/
theorem bergmanDist_nonneg {n : ℕ} (hn : 1 ≤ n) (p q : Space n) : 0 ≤ bergmanDist hn p q :=
  mul_nonneg zero_le_two (Real.arcosh_nonneg (bergmanRatio_ge_one hn
    (isLift_stdLift hn (coeInterior p)).isNegative_of_interior
    (isLift_stdLift hn (coeInterior q)).isNegative_of_interior))
@[simp] theorem bergmanDist_self {n : ℕ} (hn : 1 ≤ n) (p : Space n) : bergmanDist hn p p = 0 := by
  set z := stdLift hn (coeInterior p)
  have hz : hermQuad z < 0 := (isLift_stdLift hn (coeInterior p)).isNegative_of_interior
  rw [bergmanDist_def, hermForm_self_eq_coe, Quaternion.norm_coe, Real.norm_eq_abs,
    abs_of_neg hz, ← neg_mul_neg (hermQuad z) (hermQuad z), Real.sqrt_mul_self (by linarith),
    div_self (by linarith), Real.arcosh_zero, mul_zero]

/-- Symmetry: `bergmanDist hn p q = bergmanDist hn q p`. -/
theorem bergmanDist_comm {n : ℕ} (hn : 1 ≤ n) (p q : Space n) :
    bergmanDist hn p q = bergmanDist hn q p := by
  rw [bergmanDist_def, bergmanDist_def, norm_hermForm_comm, mul_comm (hermQuad _)]

/-- Definiteness: `bergmanDist hn p q = 0 ↔ p = q`. -/
theorem bergmanDist_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) {p q : Space n} :
    bergmanDist hn p q = 0 ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact bergmanDist_self hn p⟩
  set z := stdLift hn (coeInterior p)
  set w := stdLift hn (coeInterior q)
  have hz : IsNegative z := (isLift_stdLift hn (coeInterior p)).isNegative_of_interior
  have hw : IsNegative w := (isLift_stdLift hn (coeInterior q)).isNegative_of_interior
  have hprod : 0 < hermQuad z * hermQuad w := mul_pos_of_neg_of_neg hz hw
  have hcosh := cosh_half_bergmanDist_sq hn (isLift_stdLift hn (coeInterior p))
    (isLift_stdLift hn (coeInterior q))
  rw [h, zero_div, Real.cosh_zero, one_pow] at hcosh
  obtain ⟨c, hc⟩ := (reversed_cauchy_schwarz hn hz hw).2.mp
    (by linarith [(eq_div_iff hprod.ne').mp hcosh])
  have hc0 : c ≠ 0 := fun h0 ↦ hw.ne_zero (by rw [hc, h0, vecScale_zero])
  have hlift : IsLift (coeInterior p) w := hc ▸ (isLift_stdLift hn (coeInterior p)).vecScale hc0
  exact coeInterior_injective n (hlift.eq_point (isLift_stdLift hn (coeInterior q)))

/-- Lift $(-e^t, 0, \dots, 0, 1)^T$ of the vertical geodesic at $t \in \mathbb{R}$. -/
noncomputable def verticalGeodesicLift (n : ℕ) (t : ℝ) : Fin (n + 1) → ℍ[ℝ] :=
  Pi.single 0 (-(Real.exp t : ℍ[ℝ])) + originLift n

theorem verticalGeodesicLift_def (n : ℕ) (t : ℝ) :
    verticalGeodesicLift n t = Pi.single 0 (-(Real.exp t : ℍ[ℝ])) + originLift n := (rfl)
@[simp] theorem hermQuad_verticalGeodesicLift {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    hermQuad (verticalGeodesicLift n t) = -2 * Real.exp t := by
  rw [hermQuad_eq hn]
  have h0 : verticalGeodesicLift n t 0 = -(Real.exp t : ℍ[ℝ]) := by
    simp [verticalGeodesicLift, originLift_of_ne_last (fin_zero_ne_last hn)]
  have hlast : verticalGeodesicLift n t (Fin.last n) = 1 := by
    simp [verticalGeodesicLift, fin_last_ne_zero hn]
  have hmid : ∀ i ∈ midFinset n, ‖verticalGeodesicLift n t i‖ ^ 2 = 0 := fun i hi ↦ by
    rcases mem_midFinset_iff.mp hi with ⟨hi0, hil⟩; simp [verticalGeodesicLift, hi0, hil]
  rw [h0, hlast, mul_one, star_neg, Quaternion.star_coe, Quaternion.re_neg, Quaternion.re_coe,
    Finset.sum_eq_zero hmid, add_zero]; ring

/-- For $n \ge 1$, `verticalGeodesicLift n t` lies in the negative cone. -/
theorem isNegative_verticalGeodesicLift {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    IsNegative (verticalGeodesicLift n t) := by
  rw [isNegative_iff, hermQuad_verticalGeodesicLift hn]; linarith [Real.exp_pos t]

/-- Unit-speed vertical geodesic
$\gamma(t) = \mathbb{P}(-e^t, 0, \dots, 0, 1) \in \mathbf{H}_{\mathbb{H}}^n$. -/
noncomputable def verticalGeodesic {n : ℕ} (hn : 1 ≤ n) (t : ℝ) : Space n :=
  mkSpace (verticalGeodesicLift n t) (isNegative_verticalGeodesicLift hn t)

theorem verticalGeodesic_def {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    verticalGeodesic hn t =
      mkSpace (verticalGeodesicLift n t) (isNegative_verticalGeodesicLift hn t) := (rfl)

/-- The vector `verticalGeodesicLift n t` is a homogeneous lift of `verticalGeodesic hn t`. -/
theorem isLift_verticalGeodesic {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    IsLift (coeInterior (verticalGeodesic hn t)) (verticalGeodesicLift n t) :=
  ⟨(isNegative_verticalGeodesicLift hn t).ne_zero, rfl⟩

/-- Distance along the vertical geodesic from `basePoint`:
$\rho(\gamma(t), \text{basePoint}) = |t|$. -/
theorem bergmanDist_geodesic_points {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    bergmanDist hn (verticalGeodesic hn t) (basePoint hn) = |t| := by
  have hlift_b : IsLift (coeInterior (basePoint hn)) (baseLift n) :=
    ⟨(isNegative_baseLift hn).ne_zero, rfl⟩
  have hform : hermForm (verticalGeodesicLift n t) (baseLift n) =
      -((Real.exp t + 1 : ℝ) : ℍ[ℝ]) := by
    rw [hermForm_eq hn]
    have ht0 : verticalGeodesicLift n t 0 = -(Real.exp t : ℍ[ℝ]) := by
      simp [verticalGeodesicLift, originLift_of_ne_last (fin_zero_ne_last hn)]
    have htlast : verticalGeodesicLift n t (Fin.last n) = 1 := by
      simp [verticalGeodesicLift, fin_last_ne_zero hn]
    have hb0 : baseLift n 0 = -1 := by
      simp [baseLift, originLift_of_ne_last (fin_zero_ne_last hn)]
    have hblast : baseLift n (Fin.last n) = 1 := by
      simp [baseLift, inftyLift_of_ne_zero (fin_last_ne_zero hn)]
    have hmid : ∀ i ∈ midFinset n, star (baseLift n i) * verticalGeodesicLift n t i = 0 :=
      fun i hi ↦ by rcases mem_midFinset_iff.mp hi with ⟨hi0, hil⟩; simp [baseLift, hi0, hil]
    rw [hb0, htlast, hblast, ht0, Finset.sum_eq_zero hmid, add_zero, star_neg, star_one, mul_one,
      one_mul, Quaternion.coe_add, Quaternion.coe_one, neg_add, add_comm]
  have hcosh_eq : Real.cosh (bergmanDist hn (verticalGeodesic hn t) (basePoint hn) / 2) =
      Real.cosh (|t| / 2) := by
    rw [cosh_half_bergmanDist hn (isLift_verticalGeodesic hn t) hlift_b, hform, norm_neg,
      Quaternion.norm_coe, Real.norm_eq_abs, abs_of_pos (by positivity),
      hermQuad_verticalGeodesicLift hn, hermQuad_baseLift hn,
      show |t| / 2 = |t / 2| by rw [abs_div, abs_two], Real.cosh_abs, Real.cosh_eq]
    have hsq : Real.exp (t / 2) ^ 2 = Real.exp t := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    have hsqrt : Real.sqrt (-2 * Real.exp t * -2) = 2 * Real.exp (t / 2) := by
      rw [show -2 * Real.exp t * -2 = (2 * Real.exp (t / 2)) ^ 2 by rw [mul_pow, hsq]; ring]
      exact Real.sqrt_sq (by positivity)
    rw [hsqrt, Real.exp_neg]
    field_simp [(Real.exp_pos (t / 2)).ne']; rw [hsq]
  linarith [Real.cosh_injOn (div_nonneg (bergmanDist_nonneg hn _ _) zero_le_two)
    (div_nonneg (abs_nonneg t) zero_le_two) hcosh_eq]

/-- Bergman distance from a point $z \in \mathbf{H}_{\mathbb{H}}^n$ to a subset
$S \subseteq \mathbf{H}_{\mathbb{H}}^n$, defined via `sInf`. -/
noncomputable def bergmanInfDist {n : ℕ} (hn : 1 ≤ n) (S : Set (Space n)) (z : Space n) : ℝ :=
  sInf (bergmanDist hn z '' S)

theorem bergmanInfDist_def {n : ℕ} (hn : 1 ≤ n) (S : Set (Space n)) (z : Space n) :
    bergmanInfDist hn S z = sInf (bergmanDist hn z '' S) := (rfl)

/-- The set of Bergman distances from `z` to `S` is bounded below by `0`. -/
theorem bergmanInfDist_bddBelow {n : ℕ} (hn : 1 ≤ n) (S : Set (Space n)) (z : Space n) :
    BddBelow (bergmanDist hn z '' S) :=
  ⟨0, fun _ ⟨_, _, hy⟩ ↦ hy ▸ bergmanDist_nonneg hn z _⟩

/-- Nonnegativity of `bergmanInfDist`. -/
theorem bergmanInfDist_nonneg {n : ℕ} (hn : 1 ≤ n) (S : Set (Space n)) (z : Space n) :
    0 ≤ bergmanInfDist hn S z :=
  Real.sInf_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ bergmanDist_nonneg hn z _

/-- Upper bound `bergmanInfDist hn S z ≤ bergmanDist hn z w` for `w ∈ S`. -/
theorem bergmanInfDist_le {n : ℕ} (hn : 1 ≤ n) {S : Set (Space n)} {z w : Space n}
    (hw : w ∈ S) : bergmanInfDist hn S z ≤ bergmanDist hn z w :=
  csInf_le (bergmanInfDist_bddBelow hn S z) ⟨w, hw, rfl⟩

/-- Greatest lower bound property of `bergmanInfDist` for nonempty `S`. -/
theorem le_bergmanInfDist {n : ℕ} (hn : 1 ≤ n) {S : Set (Space n)} (hS : S.Nonempty)
    {z : Space n} {r : ℝ} (hr : ∀ w ∈ S, r ≤ bergmanDist hn z w) : r ≤ bergmanInfDist hn S z :=
  le_csInf (hS.image _) (fun _ ⟨w, hw, hy⟩ ↦ hy ▸ hr w hw)

/-- If `w ∈ S` minimizes `bergmanDist hn z`, then `bergmanInfDist hn S z = bergmanDist hn z w`. -/
theorem bergmanInfDist_eq_of_isLeast {n : ℕ} (hn : 1 ≤ n) {S : Set (Space n)} {z w : Space n}
    (hw : w ∈ S) (hmin : ∀ u ∈ S, bergmanDist hn z w ≤ bergmanDist hn z u) :
    bergmanInfDist hn S z = bergmanDist hn z w :=
  le_antisymm (bergmanInfDist_le hn hw) (le_bergmanInfDist hn ⟨w, hw⟩ hmin)

end BergmanMetric

end QuaternionicHyperbolic
