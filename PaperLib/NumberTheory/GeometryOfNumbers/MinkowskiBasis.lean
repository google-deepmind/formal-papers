module

public import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski
public import PaperLib.NumberTheory.GeometryOfNumbers.VoronoiCovering

import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Minkowski-Reduced Lattice Bases, Greedy Existence, and Mahler's Successive-Minima Bounds

Theory of Minkowski-reduced `ℤ`-bases of discrete `ℤ`-submodules and full `ℤ`-lattices in normed
spaces: coprime-tail norm minimality, equivalence with greedy prefix-preserving basis-extension
minimality via unimodular integer column completion, greedy existence on every finite-rank discrete
lattice, Mahler's `(3 / 2)^i` successive-minima inequality, Euclidean covolume product and
individual basis-vector bounds, and concrete positive and negative planar witnesses on `ℤ²`.

## Main declarations

- **Minkowski-reduced basis predicate and basis-extension equivalence**:
  `ZLattice.IsMinkowskiBasis`, `ZLattice.isMinkowskiBasis_def`, `ZLattice.isMinkowskiBasis_iff`,
  `ZLattice.IsMinkowskiBasis.norm_le_of_gcd_repr_eq_one`,
  `ZLattice.exists_basis_extend_iff_gcd_eq_one`,
  `ZLattice.isMinkowskiBasis_iff_forall_basis_extend`.
- **Basic properties and isometric invariance**:
  `ZLattice.coe_basis_ne_zero`, `ZLattice.norm_coe_basis_pos`,
  `ZLattice.IsMinkowskiBasis.norm_mono`, `ZLattice.IsMinkowskiBasis.norm_zero_le_of_mem`,
  `ZLattice.isMinkowskiBasis_reindex_finCongr`,
  `ZLattice.isMinkowskiBasis_map_linearIsometry_iff`,
  `ZLattice.IsMinkowskiBasis.map_linearIsometry`,
  `ZLattice.isMinkowskiBasis_comap_linearIsometryEquiv_iff`.
- **Greedy existence of Minkowski-reduced bases**:
  `ZLattice.exists_isMinkowskiBasis_of_basis`, `ZLattice.exists_isMinkowskiBasis`,
  `ZLattice.exists_isMinkowskiBasis_of_discrete`.
- **Mahler's successive-minima bounds and Euclidean covolume inequalities**:
  `ZLattice.IsMinkowskiBasis.norm_zero_eq_successiveMin_closedBall`,
  `ZLattice.IsMinkowskiBasis.norm_le_max_mul_successiveMin_closedBall`,
  `ZLattice.IsMinkowskiBasis.norm_le_three_halves_pow_mul_successiveMin_closedBall`,
  `ZLattice.IsMinkowskiBasis.norm_zero_eq_successiveMin`,
  `ZLattice.IsMinkowskiBasis.norm_le_max_mul_successiveMin`,
  `ZLattice.IsMinkowskiBasis.norm_le_three_halves_pow_mul_successiveMin`,
  `ZLattice.IsMinkowskiBasis.prod_norm_le_mul_covolume`,
  `ZLattice.IsMinkowskiBasis.norm_le_mul_covolume_of_forall_le_norm`.
- **Standard Euclidean and planar shear witnesses**:
  `ZLattice.stdEuclideanBasis`, `ZLattice.stdEuclideanBasis_def`,
  `ZLattice.coe_stdEuclideanBasis_apply`, `ZLattice.stdPlanarBasis`,
  `ZLattice.isMinkowskiBasis_stdEuclideanBasis`, `ZLattice.isMinkowskiBasis_stdPlanarBasis`,
  `ZLattice.planarShearEquiv`, `ZLattice.planarShearEquiv_def`,
  `ZLattice.planarShearEquiv_apply`, `ZLattice.planarShearEquiv_symm_apply`,
  `ZLattice.planarShearBasis`, `ZLattice.planarShearBasis_def`,
  `ZLattice.coe_planarShearBasis_zero`, `ZLattice.coe_planarShearBasis_one`,
  `ZLattice.not_isMinkowskiBasis_planarShearBasis`,
  `ZLattice.exists_isMinkowskiBasis_stdPlanarLattice`,
  `ZLattice.exists_not_isMinkowskiBasis_stdPlanarLattice`.

## References

* Peter Koymans, Jesse Thorner, *Bounds for moments of $\ell$-torsion in class groups*,
  arXiv:2309.07204 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Module Set Submodule
open scoped Matrix Pointwise Topology

namespace ZLattice

/-! ## Minkowski-Reduced Lattice Bases and Basis-Extension Characterization -/

section DefAndEquiv

variable {E : Type*} [NormedAddCommGroup E] {L : Submodule ℤ E} {n : ℕ}

/-- A `ℤ`-basis `b` of a `ℤ`-submodule `L ⊆ E` of a normed additive commutative group `E` is
*Minkowski-reduced* (or a *Minkowski basis*) if for every index `i : Fin n` and every integer
coordinate tuple `c : Fin n → ℤ` whose tail `(c i, …, c (n - 1))` has greatest common divisor `1`,
`‖(b i : E)‖ ≤ ‖∑ j : Fin n, c j • (b j : E)‖`. -/
def IsMinkowskiBasis (b : Module.Basis (Fin n) ℤ L) : Prop :=
  ∀ (i : Fin n) (c : Fin n → ℤ),
    (Finset.Ici i).gcd (fun j ↦ (c j).natAbs) = 1 →
      ‖(b i : E)‖ ≤ ‖∑ j : Fin n, c j • (b j : E)‖

/-- Definitional unfolding of `ZLattice.IsMinkowskiBasis`. -/
theorem isMinkowskiBasis_def (b : Module.Basis (Fin n) ℤ L) :
    IsMinkowskiBasis b =
      ∀ (i : Fin n) (c : Fin n → ℤ),
        (Finset.Ici i).gcd (fun j ↦ (c j).natAbs) = 1 →
          ‖(b i : E)‖ ≤ ‖∑ j : Fin n, c j • (b j : E)‖ := by rfl

/-- Unfolded characterization of `ZLattice.IsMinkowskiBasis`. -/
@[grind =]
theorem isMinkowskiBasis_iff {b : Module.Basis (Fin n) ℤ L} :
    IsMinkowskiBasis b ↔
      ∀ (i : Fin n) (c : Fin n → ℤ),
        (Finset.Ici i).gcd (fun j ↦ (c j).natAbs) = 1 →
          ‖(b i : E)‖ ≤ ‖∑ j : Fin n, c j • (b j : E)‖ := Iff.rfl

/-- Coordinate-representation form of `ZLattice.IsMinkowskiBasis`: if `v : L` has coprime
coordinates in `b` from index `i` onward, then `‖(b i : E)‖ ≤ ‖(v : E)‖`. -/
theorem IsMinkowskiBasis.norm_le_of_gcd_repr_eq_one {b : Module.Basis (Fin n) ℤ L}
    (hb : IsMinkowskiBasis b) {i : Fin n} {v : L}
    (hgcd : (Finset.Ici i).gcd (fun j ↦ (b.repr v j).natAbs) = 1) :
    ‖(b i : E)‖ ≤ ‖(v : E)‖ := by
  have hv : (v : E) = ∑ j : Fin n, b.repr v j • (b j : E) := by
    change L.subtype v = _; rw [← b.sum_repr v, map_sum]; simp
  rw [hv]; exact hb i (fun j ↦ b.repr v j) hgcd

private def twoByTwoBlock (p q r s : ℤ) (k : ℕ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℤ :=
  Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 0 then p else if j.val = 1 then q else 0)
    else if i.val = 1 then (if j.val = 0 then r else if j.val = 1 then s else 0)
    else if i = j then 1 else 0

private lemma twoByTwoBlock_mul (p q r s p' q' r' s' : ℤ) (k : ℕ) :
    twoByTwoBlock p q r s k * twoByTwoBlock p' q' r' s' k =
      twoByTwoBlock (p * p' + q * r') (p * q' + q * s') (r * p' + s * r') (r * q' + s * s') k := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [twoByTwoBlock, Matrix.of_apply, Fin.val_zero, Fin.val_succ, zero_add,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.succ_inj, ↓reduceIte]
  rcases i with ⟨_ | _ | i', hi⟩ <;> rcases j with ⟨_ | _ | j', hj⟩
  · simp [Fin.ext_iff]
  · simp [Fin.ext_iff]
  · simp [Fin.ext_iff]
  · simp [Fin.ext_iff]
  · simp [Fin.ext_iff]
  · simp [Fin.ext_iff]
  · simp [Fin.ext_iff]
  · simp [Fin.ext_iff]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.succ_inj, ↓reduceIte, mul_zero,
      zero_add, Fin.val_succ, Fin.ext_iff]
    trans ∑ x : Fin k, if x = ⟨i', by omega⟩ then (if i' = j' then (1 : ℤ) else 0) else 0
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Fin.ext_iff]; split_ifs <;> omega
    · simp

private lemma twoByTwoBlock_one (k : ℕ) : twoByTwoBlock 1 0 0 1 k = 1 := by
  ext i j; simp only [twoByTwoBlock, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> omega

private def padTopOneGL {m : ℕ} (N : GL (Fin (m + 1)) ℤ) : GL (Fin (m + 2)) ℤ where
  val := Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
      (fun a ↦ Fin.cases 0 (fun b ↦ (N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) a b) j) i
  inv := Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
      (fun a ↦ Fin.cases 0
        (fun b ↦ ((N⁻¹ : GL (Fin (m + 1)) ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) a b) j) i
  val_inv := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases (fun j ↦ ?_) (fun a j ↦ ?_) i j
    · refine Fin.cases (by simp) (fun b ↦ by simp [(Fin.succ_ne_zero b).symm]) j
    · refine Fin.cases (by simp) (fun b ↦ by simp [Matrix.one_apply, Fin.succ_inj,
        ← Matrix.mul_apply]) j
  inv_val := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases (fun j ↦ ?_) (fun a j ↦ ?_) i j
    · refine Fin.cases (by simp) (fun b ↦ by simp [(Fin.succ_ne_zero b).symm]) j
    · refine Fin.cases (by simp) (fun b ↦ by simp [Matrix.one_apply, Fin.succ_inj,
        ← Matrix.mul_apply]) j

private lemma exists_gl_col_zero_of_gcd_eq_one :
    ∀ {m : ℕ} {u : Fin (m + 1) → ℤ},
      Finset.univ.gcd (fun j : Fin (m + 1) ↦ (u j).natAbs) = 1 →
        ∃ D : GL (Fin (m + 1)) ℤ,
          ∀ j : Fin (m + 1), (D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) j 0 = u j
  | 0, u, hgcd => by
    have hdvd : (u 0).natAbs ∣ Finset.univ.gcd (fun j : Fin 1 ↦ (u j).natAbs) :=
      Finset.dvd_gcd fun j _ ↦ by rw [Fin.eq_zero j]
    rw [hgcd] at hdvd
    have h1 : (u 0).natAbs = 1 := Nat.eq_one_of_dvd_one hdvd
    have hsq : u 0 * u 0 = 1 := by
      have hnat := Int.natAbs_mul_self' (u 0); rw [h1] at hnat; exact_mod_cast hnat.symm
    refine ⟨⟨Matrix.of fun _ _ ↦ u 0, Matrix.of fun _ _ ↦ u 0, ?_, ?_⟩, fun j ↦ ?_⟩
    · ext a b; rw [Fin.eq_zero a, Fin.eq_zero b, Matrix.mul_apply, Fin.sum_univ_one]; simp [hsq]
    · ext a b; rw [Fin.eq_zero a, Fin.eq_zero b, Matrix.mul_apply, Fin.sum_univ_one]; simp [hsq]
    · rw [Fin.eq_zero j]; rfl
  | m + 1, u, hgcd => by
    set u' : Fin (m + 1) → ℤ := fun k ↦ u k.succ
    set g' : ℕ := Finset.univ.gcd (fun k : Fin (m + 1) ↦ (u' k).natAbs)
    have hcop : Nat.gcd (u 0).natAbs g' = 1 := by
      have hdvd : Nat.gcd (u 0).natAbs g' ∣
          Finset.univ.gcd (fun j : Fin (m + 2) ↦ (u j).natAbs) :=
        Finset.dvd_gcd fun j _ ↦ Fin.cases (Nat.gcd_dvd_left _ _) (fun k ↦
          (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (s := Finset.univ)
            (f := fun r : Fin (m + 1) ↦ (u' r).natAbs) (Finset.mem_univ k))) j
      rw [hgcd] at hdvd; exact Nat.eq_one_of_dvd_one hdvd
    let w : Fin (m + 1) → ℤ := if g' = 0 then Pi.single 0 1 else fun k ↦ u' k / (g' : ℤ)
    have hgw : ∀ k : Fin (m + 1), (g' : ℤ) * w k = u' k := fun k ↦ by
      have hdvd_nat : g' ∣ (u' k).natAbs := Finset.gcd_dvd (Finset.mem_univ k)
      by_cases hg0 : g' = 0
      · rw [hg0, Nat.zero_dvd, Int.natAbs_eq_zero] at hdvd_nat; simp [hg0, hdvd_nat]
      · simp only [w, hg0, ↓reduceIte]; exact Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr hdvd_nat)
    have hw_gcd : Finset.univ.gcd (fun k : Fin (m + 1) ↦ (w k).natAbs) = 1 := by
      by_cases hg0 : g' = 0
      · refine Nat.eq_one_of_dvd_one ?_
        have hmem := Finset.gcd_dvd (s := Finset.univ)
          (f := fun k : Fin (m + 1) ↦ (w k).natAbs) (Finset.mem_univ 0)
        simpa [w, hg0] using hmem
      · have hg_pos : 0 < g' := Nat.pos_of_ne_zero hg0
        set h := Finset.univ.gcd (fun k : Fin (m + 1) ↦ (w k).natAbs)
        have hmul_dvd : g' * h ∣ g' * 1 := by
          rw [mul_one]; refine Finset.dvd_gcd fun k _ ↦ ?_
          have hwk : h ∣ (w k).natAbs := Finset.gcd_dvd (Finset.mem_univ k)
          have heq : (u' k).natAbs = g' * (w k).natAbs := by
            rw [← hgw k, Int.natAbs_mul, Int.natAbs_natCast]
          rw [heq]; exact Nat.mul_dvd_mul_left g' hwk
        exact Nat.eq_one_of_dvd_one ((Nat.mul_dvd_mul_iff_left hg_pos).mp hmul_dvd)
    obtain ⟨N, hN⟩ := exists_gl_col_zero_of_gcd_eq_one hw_gcd
    set s : ℤ := Int.gcdA (u 0) (g' : ℤ)
    set t : ℤ := Int.gcdB (u 0) (g' : ℤ)
    have hbez : u 0 * s + (g' : ℤ) * t = 1 := by
      have h := Int.gcd_eq_gcd_ab (u 0) (g' : ℤ)
      have hgcd_int : Int.gcd (u 0) (g' : ℤ) = 1 := by simpa [Int.gcd] using hcop
      rw [hgcd_int] at h; simpa [s, t] using h.symm
    let B : GL (Fin (m + 2)) ℤ :=
      { val := twoByTwoBlock (u 0) (-t) (g' : ℤ) s m
        inv := twoByTwoBlock s t (-(g' : ℤ)) (u 0) m
        val_inv := by rw [twoByTwoBlock_mul, ← twoByTwoBlock_one m]; congr 1 <;> linarith [hbez]
        inv_val := by rw [twoByTwoBlock_mul, ← twoByTwoBlock_one m]; congr 1 <;> linarith [hbez] }
    refine ⟨padTopOneGL N * B, fun j ↦ ?_⟩
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases (by simp [padTopOneGL, B, twoByTwoBlock]) (fun k ↦ ?_) j
    rw [Fin.sum_univ_succ]
    have htail : ∑ x : Fin m, (padTopOneGL N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ)
        k.succ x.succ.succ * (B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ) x.succ.succ 0 = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        simp only [B, twoByTwoBlock, Matrix.of_apply, Fin.val_succ, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, Nat.succ_inj, Fin.succ_ne_zero, ↓reduceIte, mul_zero]
    rw [htail, add_zero]
    simp only [padTopOneGL, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, zero_mul, zero_add,
      B, twoByTwoBlock, Fin.val_succ, Fin.val_zero, one_ne_zero, ↓reduceIte, hN k]
    linarith [hgw k]

private lemma embedTailMat_mul {n : ℕ} (i : Fin n) {m : ℕ} (hm : i.val + (m + 1) = n)
    (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) :
    (Matrix.of fun j k : Fin n ↦
      if hj : i ≤ j then if hk : i ≤
          k then A ⟨j.val - i.val, by omega⟩ ⟨k.val - i.val, by omega⟩ else 0
      else if j = k then 1 else 0) *
    (Matrix.of fun j k : Fin n ↦
      if hj : i ≤ j then if hk : i ≤
          k then B ⟨j.val - i.val, by omega⟩ ⟨k.val - i.val, by omega⟩ else 0
      else if j = k then 1 else 0) =
    Matrix.of fun j k : Fin n ↦
      if hj : i ≤ j then
        if hk : i ≤ k then (A * B) ⟨j.val - i.val, by omega⟩ ⟨k.val - i.val, by omega⟩ else 0
      else if j = k then 1 else 0 := by
  ext j k; rw [Matrix.mul_apply]; simp only [Matrix.of_apply]
  by_cases hj : i ≤ j
  · simp only [hj, ↓reduceDIte]
    by_cases hk : i ≤ k
    · simp only [hk, ↓reduceDIte, Matrix.mul_apply]
      let φ : Fin (m + 1) ↪ Fin n :=
        ⟨fun r ↦ ⟨i.val + r.val, by omega⟩, fun r₁ r₂ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)⟩
      have hφ_val : ∀ r : Fin (m + 1), (φ r).val = i.val + r.val := fun _ ↦ rfl
      have hsub : ∑ l : Fin n,
          (if hl : i ≤ l then A ⟨j.val - i.val, by omega⟩ ⟨l.val - i.val, by omega⟩ else 0) *
            (if hl : i ≤ l then B ⟨l.val - i.val, by omega⟩ ⟨k.val - i.val, by omega⟩
              else if l = k then 1 else 0) =
          ∑ l ∈ Finset.map φ Finset.univ,
            (if hl : i ≤ l then A ⟨j.val - i.val, by omega⟩ ⟨l.val - i.val, by omega⟩ else 0) *
              (if hl : i ≤ l then B ⟨l.val - i.val, by omega⟩ ⟨k.val - i.val, by omega⟩
                else if l = k then 1 else 0) := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ ?_).symm
        have hnot : ¬ i ≤ l := fun hil ↦ hl <| Finset.mem_map.mpr
          ⟨⟨l.val - i.val, by omega⟩, Finset.mem_univ _,
            Fin.ext ((hφ_val _).trans (Nat.add_sub_of_le (Fin.le_def.mp hil)))⟩
        simp [hnot]
      rw [hsub, Finset.sum_map]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hir : i ≤ φ r := Fin.le_def.mpr (by rw [hφ_val]; exact Nat.le_add_right i.val r.val)
      have hsub_r : (⟨(φ r).val - i.val, by omega⟩ : Fin (m + 1)) = r :=
        Fin.ext (by rw [Fin.val_mk, hφ_val]; omega)
      simp only [hir, ↓reduceDIte, hsub_r]
    · simp only [hk, ↓reduceDIte]
      exact Finset.sum_eq_zero fun l _ ↦ by by_cases hl : i ≤ l <;> simp [hl]
  · simp only [hj, ↓reduceDIte]
    by_cases hk : i ≤ k
    · have hjk : ¬ j = k := fun h ↦ hj (h ▸ hk)
      simp only [hjk, ↓reduceIte]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hjl : j = l
      · subst hjl; simp [hj, hjk]
      · simp [hjl]
    · have hsum : ∑ l : Fin n,
          (if j = l then (1 : ℤ) else 0) *
            (if hl : i ≤ l then
              if hk' : i ≤ k then B ⟨l.val - i.val, by omega⟩ ⟨k.val - i.val, by omega⟩ else 0
            else if l = k then 1 else 0) =
          ∑ l : Fin n, if l = j then (if j = k then (1 : ℤ) else 0) else 0 := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hlj : l = j
        · subst hlj; simp [hj]
        · simp [hlj, Ne.symm hlj]
      rw [hsum, Finset.sum_ite_eq']; simp

private def embedTailGL {n : ℕ} (i : Fin n) {m : ℕ} (hm : i.val + (m + 1) = n)
    (D : GL (Fin (m + 1)) ℤ) : GL (Fin n) ℤ where
  val := Matrix.of fun j k ↦
    if hj : i ≤ j then
      if hk : i ≤ k then
        (D : Matrix (Fin (m + 1)) (Fin (m +
            1)) ℤ) ⟨j.val - i.val, by omega⟩ ⟨k.val - i.val, by omega⟩
      else 0
    else if j = k then 1 else 0
  inv := Matrix.of fun j k ↦
    if hj : i ≤ j then
      if hk : i ≤ k then
        ((D⁻¹ : GL (Fin (m + 1)) ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
          ⟨j.val - i.val, by omega⟩ ⟨k.val - i.val, by omega⟩
      else 0
    else if j = k then 1 else 0
  val_inv := by
    rw [embedTailMat_mul i hm]; ext j k
    simp only [Units.mul_inv, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]; split_ifs <;> omega
  inv_val := by
    rw [embedTailMat_mul i hm]; ext j k
    simp only [Units.inv_mul, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]; split_ifs <;> omega

private lemma prefixShearNilpotent_sq {n : ℕ} (i : Fin n) (c : Fin n → ℤ) :
    (Matrix.of fun j k : Fin n ↦ if j < i ∧ k = i then c j else 0) *
      (Matrix.of fun j k : Fin n ↦ if j < i ∧ k = i then c j else 0) = 0 := by
  ext j k; rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hli : l = i
  · subst hli; simp
  · simp [hli]

private def prefixShearGL {n : ℕ} (i : Fin n) (c : Fin n → ℤ) : GL (Fin n) ℤ where
  val := 1 + Matrix.of fun j k ↦ if j < i ∧ k = i then c j else 0
  inv := 1 - Matrix.of fun j k ↦ if j < i ∧ k = i then c j else 0
  val_inv := by
    calc (1 + Matrix.of fun j k ↦ if j < i ∧ k = i then c j else 0) *
          (1 - Matrix.of fun j k ↦ if j < i ∧ k = i then c j else 0)
        = 1 - (Matrix.of fun j k ↦ if j < i ∧ k = i then c j else 0) *
            (Matrix.of fun j k ↦ if j < i ∧ k = i then c j else 0) := by noncomm_ring
      _ = 1 := by rw [prefixShearNilpotent_sq, sub_zero]
  inv_val := by
    calc (1 - Matrix.of fun j k ↦ if j < i ∧ k = i then c j else 0) *
          (1 + Matrix.of fun j k ↦ if j < i ∧ k = i then c j else 0)
        = 1 - (Matrix.of fun j k ↦ if j < i ∧ k = i then c j else 0) *
            (Matrix.of fun j k ↦ if j < i ∧ k = i then c j else 0) := by noncomm_ring
      _ = 1 := by rw [prefixShearNilpotent_sq, sub_zero]

private def mulVecLinearEquiv {n : ℕ} (U : GL (Fin n) ℤ) : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) where
  toFun x := (U : Matrix (Fin n) (Fin n) ℤ) *ᵥ x
  map_add' x y := Matrix.mulVec_add _ x y
  map_smul' r x := Matrix.mulVec_smul (U : Matrix (Fin n) (Fin n) ℤ) r x
  invFun y := ((U⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) *ᵥ y
  left_inv x := by dsimp only; rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  right_inv y := by dsimp only; rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

/-- **Unimodular prefix-extension criterion**: given a `ℤ`-basis `b` of `L`, an index `i : Fin n`,
and integer coordinates `c : Fin n → ℤ`, there exists a `ℤ`-basis `b'` of `L` agreeing with `b` on
all `k < i` and having `b' i = ∑ j, c j • b j` if and only if
`(Finset.Ici i).gcd (fun j ↦ (c j).natAbs) = 1`. -/
theorem exists_basis_extend_iff_gcd_eq_one (b : Module.Basis (Fin n) ℤ L) (i : Fin n)
    (c : Fin n → ℤ) :
    (∃ b' : Module.Basis (Fin n) ℤ L,
      (∀ k : Fin n, k < i → b' k = b k) ∧ b' i = ∑ j : Fin n, c j • b j) ↔
      (Finset.Ici i).gcd (fun j ↦ (c j).natAbs) = 1 := by
  constructor
  · rintro ⟨b', hprefix, hbi⟩
    set g : ℕ := (Finset.Ici i).gcd (fun j ↦ (c j).natAbs)
    have hone : (1 : ℤ) = ∑ j ∈ Finset.Ici i, c j * b'.coord i (b j) := by
      have happ := congrArg (b'.coord i) hbi
      rw [b'.coord_apply, b'.repr_self, Finsupp.single_eq_same, map_sum] at happ
      simp only [map_zsmul, zsmul_eq_mul] at happ; rw [happ]
      refine (Finset.sum_subset (Finset.subset_univ (Finset.Ici i)) fun j _ hj ↦ ?_).symm
      have hji : j < i := not_le.mp (Finset.mem_Ici.not.mp hj)
      rw [← hprefix j hji, b'.coord_apply, b'.repr_self]; simp [hji.ne]
    have hdvd_one : (g : ℤ) ∣ 1 := by
      rw [hone]; refine Finset.dvd_sum fun j hj ↦ ?_
      exact (Int.ofNat_dvd_left.mpr
        (Finset.gcd_dvd (f := fun r : Fin n ↦ (c r).natAbs) hj)).mul_right _
    exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hdvd_one)
  · intro hgcd
    set m : ℕ := n - 1 - i.val
    have hm : i.val + (m + 1) = n := by omega
    let u : Fin (m + 1) → ℤ := fun r ↦ c ⟨i.val + r.val, by omega⟩
    have hu_gcd : Finset.univ.gcd (fun r : Fin (m + 1) ↦ (u r).natAbs) = 1 := by
      have hdvd : Finset.univ.gcd (fun r : Fin (m + 1) ↦ (u r).natAbs) ∣
          (Finset.Ici i).gcd (fun j ↦ (c j).natAbs) := by
        refine Finset.dvd_gcd fun j hj ↦ ?_
        have hij : i.val ≤ j.val := Fin.le_def.mp (Finset.mem_Ici.mp hj)
        let r : Fin (m + 1) := ⟨j.val - i.val, by omega⟩
        have hur : u r = c j := congrArg c (Fin.ext (by dsimp [r]; omega))
        rw [← hur]; exact Finset.gcd_dvd (Finset.mem_univ r)
      rw [hgcd] at hdvd; exact Nat.eq_one_of_dvd_one hdvd
    obtain ⟨D, hD⟩ := exists_gl_col_zero_of_gcd_eq_one hu_gcd
    let U : GL (Fin n) ℤ := embedTailGL i hm D * prefixShearGL i c
    let b' : Module.Basis (Fin n) ℤ L :=
      b.map (b.equivFun.trans ((mulVecLinearEquiv U).trans b.equivFun.symm))
    have hb'_apply : ∀ k : Fin n,
        b' k = ∑ j : Fin n, (U : Matrix (Fin n) (Fin n) ℤ) j k • b j := fun k ↦ by
      have hvec : mulVecLinearEquiv U (b.equivFun (b k)) =
          fun j ↦ (U : Matrix (Fin n) (Fin n) ℤ) j k := by
        ext j; simp [mulVecLinearEquiv, Matrix.mulVec, dotProduct, Module.Basis.equivFun_apply,
          Finsupp.single_apply]
      simp only [b', Module.Basis.map_apply, LinearEquiv.trans_apply, hvec,
        Module.Basis.equivFun_symm_apply]
    refine ⟨b', fun k hki ↦ ?_, ?_⟩
    · rw [hb'_apply k]
      have hcol : ∀ j : Fin n,
          (U : Matrix (Fin n) (Fin n) ℤ) j k = if j = k then 1 else 0 := fun j ↦ by
        rw [Units.val_mul, Matrix.mul_apply]
        have hshear : ∀ l : Fin n,
            (prefixShearGL i c : Matrix (Fin n) (Fin n) ℤ) l k = if l = k then 1 else 0 :=
          fun l ↦ by simp [prefixShearGL, Matrix.one_apply, hki.ne]
        simp only [hshear, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, embedTailGL, Matrix.of_apply]
        by_cases hj : i ≤ j
        · simp [hj, not_le.mpr hki, (hki.trans_le hj).ne']
        · simp [hj]
      simp [hcol]
    · rw [hb'_apply i]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; rw [Units.val_mul, Matrix.mul_apply]
      by_cases hj : i ≤ j
      · have hrow : ∀ l : Fin n, (embedTailGL i hm D : Matrix (Fin n) (Fin n) ℤ) j l *
            (prefixShearGL i c : Matrix (Fin n) (Fin n) ℤ) l i =
            if l = i then c j else 0 := fun l ↦ by
          by_cases hli : l = i
          · subst hli
            have hDj := hD ⟨j.val - l.val, by omega⟩
            have hcj : u ⟨j.val - l.val, by omega⟩ = c j :=
              congrArg c (Fin.ext (by dsimp [u]; omega))
            simp [embedTailGL, prefixShearGL, hj, hDj, hcj]
          · by_cases hil : i ≤ l
            · simp [prefixShearGL, hli, not_lt.mpr hil]
            · simp [embedTailGL, hj, hil, hli]
        simp [hrow]
      · have hji : j < i := not_le.mp hj
        have hrow : ∀ l : Fin n, (embedTailGL i hm D : Matrix (Fin n) (Fin n) ℤ) j l =
            if j = l then 1 else 0 := fun l ↦ by simp [embedTailGL, hj]
        simp [hrow, prefixShearGL, Matrix.one_apply, hji, hji.ne]

/-- **Basis-extension characterization of Minkowski-reduced bases**: a `ℤ`-basis `b` of `L` is
Minkowski-reduced if and only if for every index `i : Fin n` and every `ℤ`-basis `b'` of `L`
agreeing with `b` on all `k < i`, one has `‖(b i : E)‖ ≤ ‖(b' i : E)‖`. -/
theorem isMinkowskiBasis_iff_forall_basis_extend {b : Module.Basis (Fin n) ℤ L} :
    IsMinkowskiBasis b ↔
      ∀ (i : Fin n) (b' : Module.Basis (Fin n) ℤ L),
        (∀ k : Fin n, k < i → b' k = b k) → ‖(b i : E)‖ ≤ ‖(b' i : E)‖ := by
  constructor
  · intro hb i b' hprefix
    have hbi : b' i = ∑ j : Fin n, b.repr (b' i) j • b j := (b.sum_repr (b' i)).symm
    exact hb.norm_le_of_gcd_repr_eq_one
      ((exists_basis_extend_iff_gcd_eq_one b i (fun j ↦ b.repr (b' i) j)).mp ⟨b', hprefix, hbi⟩)
  · intro hext i c hgcd
    obtain ⟨b', hprefix, hbi⟩ := (exists_basis_extend_iff_gcd_eq_one b i c).mpr hgcd
    have hcoe : ((b' i : L) : E) = ∑ j : Fin n, c j • (b j : E) := by
      change L.subtype (b' i) = _; rw [hbi, map_sum]; simp
    rw [← hcoe]; exact hext i b' hprefix

end DefAndEquiv

/-! ## Basic Properties and Linear Isometry Transport -/

section BasicProperties

variable {E : Type*} [NormedAddCommGroup E] {L : Submodule ℤ E} {n : ℕ}

/-- Every member of a `ℤ`-basis of `L ⊆ E` is nonzero in the ambient space `E`. -/
theorem coe_basis_ne_zero (b : Module.Basis (Fin n) ℤ L) (i : Fin n) : (b i : E) ≠ 0 :=
  Submodule.coe_eq_zero.not.mpr (b.ne_zero i)

/-- Every member of a `ℤ`-basis of `L ⊆ E` has strictly positive norm in `E`. -/
theorem norm_coe_basis_pos (b : Module.Basis (Fin n) ℤ L) (i : Fin n) : 0 < ‖(b i : E)‖ :=
  norm_pos_iff.mpr (coe_basis_ne_zero b i)

/-- The norms `i ↦ ‖(b i : E)‖` of a Minkowski-reduced basis are nondecreasing. -/
theorem IsMinkowskiBasis.norm_mono {b : Module.Basis (Fin n) ℤ L} (hb : IsMinkowskiBasis b) :
    Monotone fun i : Fin n ↦ ‖(b i : E)‖ := fun i j hij ↦ by
  let c : Fin n → ℤ := Pi.single j 1
  have hgcd : (Finset.Ici i).gcd (fun k ↦ (c k).natAbs) = 1 := by
    refine Nat.eq_one_of_dvd_one ?_
    have hdvd := Finset.gcd_dvd (s := Finset.Ici i) (f := fun k : Fin n ↦ (c k).natAbs)
      (Finset.mem_Ici.mpr hij)
    simpa [c] using hdvd
  simpa [c] using hb i c hgcd

/-- Reindexing a `ℤ`-basis along `finCongr` preserves Minkowski reduction. -/
@[simp]
theorem isMinkowskiBasis_reindex_finCongr {m : ℕ} (b : Module.Basis (Fin n) ℤ L) (h : n = m) :
    IsMinkowskiBasis (b.reindex (finCongr h)) ↔ IsMinkowskiBasis b := by
  subst h; simp

/-- A `ℤ`-linear isometry `f : E →ₗᵢ[ℤ] F` transports `ℤ`-bases of `L` to `ℤ`-bases of `L.map f`
while preserving Minkowski reduction in both directions. -/
@[simp]
theorem isMinkowskiBasis_map_linearIsometry_iff {F : Type*} [NormedAddCommGroup F]
    (f : E →ₗᵢ[ℤ] F) (b : Module.Basis (Fin n) ℤ L) :
    IsMinkowskiBasis (b.map (L.equivMapOfInjective f.toLinearMap f.injective)) ↔
      IsMinkowskiBasis b := by
  simp only [isMinkowskiBasis_iff]
  refine forall₂_congr fun i c ↦ imp_congr_right fun _ ↦ ?_
  have hsum : ∑ j : Fin n, c j •
        (((b.map (L.equivMapOfInjective f.toLinearMap f.injective) j :
          L.map f.toLinearMap) : F)) =
      f (∑ j : Fin n, c j • (b j : E)) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_zsmul]; rfl
  have hi : (((b.map (L.equivMapOfInjective f.toLinearMap f.injective) i :
      L.map f.toLinearMap) : F)) = f (b i : E) := rfl
  rw [hi, hsum, f.norm_map, f.norm_map]

/-- Forward transport of `ZLattice.IsMinkowskiBasis` along a `ℤ`-linear isometry. -/
theorem IsMinkowskiBasis.map_linearIsometry {F : Type*} [NormedAddCommGroup F]
    {b : Module.Basis (Fin n) ℤ L} (hb : IsMinkowskiBasis b) (f : E →ₗᵢ[ℤ] F) :
    IsMinkowskiBasis (b.map (L.equivMapOfInjective f.toLinearMap f.injective)) :=
  (isMinkowskiBasis_map_linearIsometry_iff f b).mpr hb

end BasicProperties

section RealNormedProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : Submodule ℤ E} {n : ℕ}

/-- In a real normed space, the `0`-th vector of a Minkowski-reduced `ℤ`-basis (`0 < n`) has
minimal norm among all nonzero vectors of `L`. -/
theorem IsMinkowskiBasis.norm_zero_le_of_mem {b : Module.Basis (Fin n) ℤ L}
    (hb : IsMinkowskiBasis b) (hn : 0 < n) {v : E} (hvL : v ∈ L) (hv0 : v ≠ 0) :
    ‖(b ⟨0, hn⟩ : E)‖ ≤ ‖v‖ := by
  let c : Fin n → ℤ := fun j ↦ b.repr ⟨v, hvL⟩ j
  have hv_sum : v = ∑ j : Fin n, c j • (b j : E) := by
    change L.subtype ⟨v, hvL⟩ = _; rw [← b.sum_repr ⟨v, hvL⟩, map_sum]; simp [c]
  set g : ℕ := (Finset.Ici (⟨0, hn⟩ : Fin n)).gcd (fun j ↦ (c j).natAbs)
  have hg_dvd : ∀ j : Fin n, g ∣ (c j).natAbs := fun j ↦
    Finset.gcd_dvd (Finset.mem_Ici.mpr (Fin.le_def.mpr (Nat.zero_le _)))
  have hg_ne : g ≠ 0 := fun hg0 ↦ hv0 <| hv_sum.trans <| Finset.sum_eq_zero fun j _ ↦ by
    have hdvd := hg_dvd j; rw [hg0, Nat.zero_dvd, Int.natAbs_eq_zero] at hdvd; simp [hdvd]
  have hg_pos : 0 < g := Nat.pos_of_ne_zero hg_ne
  let d : Fin n → ℤ := fun j ↦ c j / (g : ℤ)
  have hgd : ∀ j : Fin n, (g : ℤ) * d j = c j := fun j ↦
    Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (hg_dvd j))
  have hd_gcd : (Finset.Ici (⟨0, hn⟩ : Fin n)).gcd (fun j ↦ (d j).natAbs) = 1 := by
    set h := (Finset.Ici (⟨0, hn⟩ : Fin n)).gcd (fun j ↦ (d j).natAbs)
    have hmul : g * h ∣ g * 1 := by
      rw [mul_one]; refine Finset.dvd_gcd fun j hj ↦ ?_
      have heq : (c j).natAbs = g * (d j).natAbs := by
        rw [← hgd j, Int.natAbs_mul, Int.natAbs_natCast]
      rw [heq]; exact Nat.mul_dvd_mul_left g (Finset.gcd_dvd hj)
    exact Nat.eq_one_of_dvd_one ((Nat.mul_dvd_mul_iff_left hg_pos).mp hmul)
  have hv_smul : v = (g : ℝ) • ∑ j : Fin n, d j • (b j : E) := by
    rw [hv_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Int.cast_smul_eq_zsmul ℝ (c j), ← Int.cast_smul_eq_zsmul ℝ (d j), smul_smul,
        ← hgd j, Int.cast_mul, Int.cast_natCast]
  calc ‖(b ⟨0, hn⟩ : E)‖
      ≤ ‖∑ j : Fin n, d j • (b j : E)‖ := hb ⟨0, hn⟩ d hd_gcd
    _ ≤ (g : ℝ) * ‖∑ j : Fin n, d j • (b j : E)‖ :=
        le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hg_pos)
    _ = ‖v‖ := by rw [hv_smul, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg g)]

/-- Transport of `ZLattice.IsMinkowskiBasis` along an `ℝ`-linear isometry equivalence
`e : F ≃ₗᵢ[ℝ] E` via `ZLattice.comap`. -/
@[simp]
theorem isMinkowskiBasis_comap_linearIsometryEquiv_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (e : F ≃ₗᵢ[ℝ] E) (b : Module.Basis (Fin n) ℤ L) :
    IsMinkowskiBasis
      (b.map
        ((L.equivMapOfInjective (e.toLinearEquiv.symm.toLinearMap.restrictScalars ℤ)
            e.symm.injective).trans
          (LinearEquiv.ofEq _ (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap)
            (SetLike.coe_injective (by ext x; simp [e.symm_apply_eq]))))) ↔
      IsMinkowskiBasis b := by
  have heq : L.map (e.toLinearEquiv.symm.toLinearMap.restrictScalars ℤ) =
      ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap :=
    SetLike.coe_injective (by ext x; simp [e.symm_apply_eq])
  simp only [isMinkowskiBasis_iff]
  refine forall₂_congr fun i c ↦ imp_congr_right fun _ ↦ ?_
  let b_comap := b.map ((L.equivMapOfInjective (e.toLinearEquiv.symm.toLinearMap.restrictScalars ℤ)
    e.symm.injective).trans (LinearEquiv.ofEq _ _ heq))
  have hsum : ∑ j : Fin n, c j • ((b_comap j : ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) :
      F) = e.symm (∑ j : Fin n, c j • (b j : E)) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_zsmul]; rfl
  have hi : ((b_comap i : ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) : F) =
      e.symm (b i : E) := rfl
  rw [hsum, e.symm.norm_map, hi, e.symm.norm_map]

end RealNormedProperties

/-! ## Greedy Existence of Minkowski-Reduced Bases -/

section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma finite_setOf_norm_le_of_basis {L : Submodule ℤ E} [DiscreteTopology L] {n : ℕ}
    (b₀ : Module.Basis (Fin n) ℤ L) (R : ℝ) :
    {x : L | ‖(x : E)‖ ≤ R}.Finite := by
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range fun i : Fin n ↦ (b₀ i : E))
  have : FiniteDimensional ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range _)
  have hxW : ∀ x : L, (x : E) ∈ W := fun x ↦ by
    have hx : (x : E) = ∑ i : Fin n, (b₀.repr x i : ℝ) • (b₀ i : E) := by
      change L.subtype x = _; rw [← b₀.sum_repr x, map_sum]; simp [Int.cast_smul_eq_zsmul]
    rw [hx]; exact W.sum_mem fun i _ ↦ W.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  let LW : AddSubgroup W := L.toAddSubgroup.comap W.subtype.toAddMonoidHom
  let ψ : LW → L := fun w ↦ ⟨(w.val : E), w.property⟩
  have hψ_cont : Continuous ψ :=
    Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _
  have hψ_inj : Function.Injective ψ := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : L → E) h))
  have : DiscreteTopology LW := discreteTopology_iff_isOpen_singleton.mpr fun w ↦ by
    rw [show ({w} : Set LW) = ψ ⁻¹' {ψ w} from Set.ext fun z ↦ by simp [hψ_inj.eq_iff]]
    exact hψ_cont.isOpen_preimage _ (isOpen_discrete _)
  have hfinW : (Metric.closedBall (0 : W) R ∩ (LW : Set W)).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall LW.isClosed_of_discreteTopology
  let ι : L → W := fun x ↦ ⟨(x : E), hxW x⟩
  have hι_inj : Function.Injective ι := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : W → E) h)
  exact (hfinW.preimage hι_inj.injOn).subset fun x hx ↦
    ⟨by simpa [Metric.mem_closedBall, dist_zero_right, ι] using hx, x.property⟩

/-- **Greedy existence of a Minkowski-reduced basis (from an arbitrary finite `ℤ`-basis)**:
every discrete `ℤ`-submodule `L` of a real normed space `E` admitting a `ℤ`-basis of rank `n`
admits a Minkowski-reduced `ℤ`-basis of rank `n`. -/
theorem exists_isMinkowskiBasis_of_basis {L : Submodule ℤ E} [DiscreteTopology L] {n : ℕ}
    (b₀ : Module.Basis (Fin n) ℤ L) :
    ∃ b : Module.Basis (Fin n) ℤ L, IsMinkowskiBasis b := by
  suffices h : ∀ k ≤ n, ∃ b : Module.Basis (Fin n) ℤ L,
      ∀ (i : Fin n), (i : ℕ) < k →
        ∀ (b' : Module.Basis (Fin n) ℤ L), (∀ j : Fin n, j < i → b' j = b j) →
          ‖(b i : E)‖ ≤ ‖(b' i : E)‖ by
    obtain ⟨b, hb⟩ := h n le_rfl
    exact ⟨b, isMinkowskiBasis_iff_forall_basis_extend.mpr fun i ↦ hb i i.isLt⟩
  intro k
  induction k with
  | zero => exact fun _ ↦ ⟨b₀, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨b_cur, h_cur⟩ := ih (Nat.le_of_succ_le hk)
    let i₀ : Fin n := ⟨k, hk⟩
    let S : Set L := {x : L | ‖(x : E)‖ ≤ ‖(b_cur i₀ : E)‖ ∧
      ∃ b' : Module.Basis (Fin n) ℤ L, (∀ j : Fin n, j < i₀ → b' j = b_cur j) ∧ b' i₀ = x}
    have hS_fin : S.Finite :=
      (finite_setOf_norm_le_of_basis b₀ ‖(b_cur i₀ : E)‖).subset fun _ hx ↦ hx.1
    obtain ⟨x_min, ⟨hx_le, b_next, hb_next_lt, hb_next_eq⟩, hmin⟩ :=
      S.exists_min_image (fun x : L ↦ ‖(x : E)‖) hS_fin
        ⟨b_cur i₀, le_rfl, b_cur, fun _ _ ↦ rfl, rfl⟩
    refine ⟨b_next, fun i hi b' hprefix ↦ ?_⟩
    rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with hik | hik
    · have hii₀ : i < i₀ := Fin.lt_def.mpr hik
      rw [hb_next_lt i hii₀]
      exact h_cur i hik b' fun j hji ↦ (hprefix j hji).trans (hb_next_lt j (hji.trans hii₀))
    · have hi_eq : i = i₀ := Fin.ext hik; subst hi_eq
      have hprefix_cur : ∀ j : Fin n, j < i₀ → b' j = b_cur j :=
        fun j hji ↦ (hprefix j hji).trans (hb_next_lt j hji)
      rw [hb_next_eq]
      by_cases hle : ‖(b' i₀ : E)‖ ≤ ‖(b_cur i₀ : E)‖
      · exact hmin (b' i₀) ⟨hle, b', hprefix_cur, rfl⟩
      · exact hx_le.trans (not_le.mp hle).le

/-- **Greedy existence of a Minkowski-reduced basis (for a full discrete `ℤ`-lattice)**:
every full discrete `ℤ`-lattice `L` in a finite-dimensional real normed space `E` admits a
Minkowski-reduced `ℤ`-basis indexed by `Fin (Module.finrank ℝ E)`. -/
theorem exists_isMinkowskiBasis [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L, IsMinkowskiBasis b := by
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = Module.finrank ℝ E := by
    rw [← Module.finrank_eq_card_chooseBasisIndex ℤ L, ZLattice.rank ℝ L]
  exact exists_isMinkowskiBasis_of_basis
    ((Module.Free.chooseBasis ℤ L).reindex (Fintype.equivFinOfCardEq hcard))

/-- **Greedy existence of a Minkowski-reduced basis (for any discrete `ℤ`-submodule)**:
every discrete `ℤ`-submodule `L` of a finite-dimensional real normed space `E` (of arbitrary rank
`m = Module.finrank ℝ (Submodule.span ℝ (L : Set E)) ≤ Module.finrank ℝ E`, without assuming `L`
has full rank in `E`) admits a Minkowski-reduced `ℤ`-basis indexed by `Fin m`. -/
theorem exists_isMinkowskiBasis_of_discrete [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ (Submodule.span ℝ (L : Set E)))) ℤ L,
      IsMinkowskiBasis b := by
  let W : Submodule ℝ E := Submodule.span ℝ (L : Set E)
  let LW : Submodule ℤ W := L.comap (W.subtype.restrictScalars ℤ)
  let ψ : LW → L := fun w ↦ ⟨(w.val : E), w.property⟩
  have hψ_cont : Continuous ψ :=
    Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) _
  have hψ_inj : Function.Injective ψ := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : L → E) h))
  have _ : DiscreteTopology LW := discreteTopology_iff_isOpen_singleton.mpr fun w ↦ by
    rw [show ({w} : Set LW) = ψ ⁻¹' {ψ w} from Set.ext fun z ↦ by simp [hψ_inj.eq_iff]]
    exact hψ_cont.isOpen_preimage _ (isOpen_discrete _)
  have hmap_W : Submodule.map W.subtype (Submodule.span ℝ (LW : Set W)) = W := by
    rw [Submodule.map_span]
    have himg : W.subtype '' (LW : Set W) = (L : Set E) := by
      ext x
      constructor
      · rintro ⟨⟨y, _⟩, hyL, rfl⟩; exact hyL
      · intro hxL; exact ⟨⟨x, Submodule.subset_span hxL⟩, hxL, rfl⟩
    rw [himg]
  have _ : IsZLattice ℝ LW := ⟨by
    apply Submodule.map_injective_of_injective W.injective_subtype
    rw [hmap_W, Submodule.map_top, Submodule.range_subtype]⟩
  obtain ⟨bW, hbW⟩ := exists_isMinkowskiBasis LW
  let f : W →ₗᵢ[ℤ] E :=
    { toLinearMap := W.subtype.restrictScalars ℤ
      norm_map' := fun _ ↦ rfl }
  have hmap_L : LW.map f.toLinearMap = L := by
    ext x
    constructor
    · rintro ⟨_, hw, rfl⟩; exact hw
    · intro hx; exact ⟨⟨x, Submodule.subset_span hx⟩, hx, rfl⟩
  let eL : LW.map f.toLinearMap ≃ₗ[ℤ] L := LinearEquiv.ofEq _ _ hmap_L
  let b : Module.Basis (Fin (Module.finrank ℝ W)) ℤ L :=
    (bW.map (LW.equivMapOfInjective f.toLinearMap W.injective_subtype)).map eL
  refine ⟨b, ?_⟩
  have hb1 : IsMinkowskiBasis
      (bW.map (LW.equivMapOfInjective f.toLinearMap W.injective_subtype)) :=
    hbW.map_linearIsometry f
  rw [isMinkowskiBasis_iff] at hb1 ⊢
  intro i c hc
  simpa [b, eL] using hb1 i c hc

end Existence

/-! ## Mahler's Successive-Minima Bounds and Euclidean Covolume Inequalities -/

section MahlerBound

private lemma half_add_half_sum_three_halves_pow :
    ∀ m : ℕ, (1 / 2 : ℝ) + (1 / 2 : ℝ) * ∑ k ∈ Finset.range m, (3 / 2 : ℝ) ^ k =
      (3 / 2 : ℝ) ^ m - 1 / 2
  | 0 => by norm_num
  | m + 1 => by
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, half_add_half_sum_three_halves_pow m, pow_succ]
    ring

private lemma max_one_three_halves_pow_sub_half_le (m : ℕ) :
    max (1 : ℝ) ((3 / 2 : ℝ) ^ m - 1 / 2) ≤ (3 / 2 : ℝ) ^ m :=
  max_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3 / 2)) (by linarith)

section NormedMahler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma zero_mem_interior_closedBall_one :
    (0 : E) ∈ interior (ConvexBody.closedBall (0 : E) 1 zero_le_one : Set E) := by
  rw [ConvexBody.coe_closedBall]
  exact mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall,
    Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩

private lemma gauge_closedBall_one (x : E) :
    gauge (ConvexBody.closedBall (0 : E) 1 zero_le_one : Set E) x = ‖x‖ := by
  rw [ConvexBody.coe_closedBall, gauge_closedBall zero_le_one, div_one]

/-- In any finite-dimensional real normed space `E` of positive dimension, the `0`-th vector of a
Minkowski-reduced `ℤ`-basis of a full discrete lattice `L` has norm equal to the `0`-th successive
minimum of `L` with respect to the closed unit ball `ConvexBody.closedBall (0 : E) zero_le_one`. -/
theorem IsMinkowskiBasis.norm_zero_eq_successiveMin_closedBall {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L}
    (hb : IsMinkowskiBasis b) (hE : 0 < Module.finrank ℝ E) :
    ‖(b ⟨0, hE⟩ : E)‖ =
      successiveMin L (ConvexBody.closedBall (0 : E) 1 zero_le_one) ⟨0, hE⟩ := by
  set B₁ := ConvexBody.closedBall (0 : E) 1 zero_le_one
  have h0B₁ : (0 : E) ∈ interior (B₁ : Set E) := zero_mem_interior_closedBall_one
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha, haL⟩ := exists_linearIndependent_gauge_eq_successiveMin L h0B₁
    have hle := hb.norm_zero_le_of_mem hE (haL ⟨0, hE⟩).1 (ha.ne_zero ⟨0, hE⟩)
    rwa [← gauge_closedBall_one (a ⟨0, hE⟩), (haL ⟨0, hE⟩).2] at hle
  · have hb_pos : 0 < ‖(b ⟨0, hE⟩ : E)‖ := norm_coe_basis_pos b ⟨0, hE⟩
    have hb_mem : (b ⟨0, hE⟩ : E) ∈ ‖(b ⟨0, hE⟩ : E)‖ • (B₁ : Set E) := by
      rw [← ConvexBody.gauge_le_iff_mem_smul h0B₁ hb_pos, gauge_closedBall_one]
    exact (successiveMin_zero_le_iff L h0B₁ hE hb_pos.le).mpr
      ⟨(b ⟨0, hE⟩ : E), (b ⟨0, hE⟩).property, coe_basis_ne_zero b ⟨0, hE⟩, hb_mem⟩

/-- **Mahler's successive-minima bound (normed-space form)**: for a full discrete lattice `L` in a
finite-dimensional real normed space `E` and any Minkowski-reduced `ℤ`-basis `b` of `L`,
`‖(b i : E)‖ ≤ max 1 ((3 / 2)^i - 1 / 2) * successiveMin L B₁ i` for every `i`. -/
theorem IsMinkowskiBasis.norm_le_max_mul_successiveMin_closedBall {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L}
    (hb : IsMinkowskiBasis b) (i : Fin (Module.finrank ℝ E)) :
    ‖(b i : E)‖ ≤ max 1 ((3 / 2 : ℝ) ^ (i : ℕ) - 1 / 2) *
      successiveMin L (ConvexBody.closedBall (0 : E) 1 zero_le_one) i := by
  set B₁ := ConvexBody.closedBall (0 : E) 1 zero_le_one
  have h0B₁ : (0 : E) ∈ interior (B₁ : Set E) := zero_mem_interior_closedBall_one
  obtain ⟨a, ha, haL⟩ := exists_linearIndependent_gauge_eq_successiveMin L h0B₁
  suffices hstrong : ∀ m : ℕ, (hm : m < Module.finrank ℝ E) →
      ‖(b ⟨m, hm⟩ : E)‖ ≤ max 1 ((3 / 2 : ℝ) ^ m - 1 / 2) * successiveMin L B₁ ⟨m, hm⟩ from
    hstrong i.val i.isLt
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    let idx : Fin (Module.finrank ℝ E) := ⟨m, hm⟩
    let W : Submodule ℝ E := Submodule.span ℝ ((fun k : Fin (Module.finrank ℝ E) ↦ (b k : E)) ''
      Set.Iio idx)
    obtain ⟨r, hr_le, har_notMem⟩ : ∃ r : Fin (Module.finrank ℝ E), r ≤ idx ∧ a r ∉ W := by
      by_contra! hall
      let v : Fin (m + 1) → E := fun s ↦ a ⟨s.val, Nat.lt_of_lt_of_le s.isLt hm⟩
      have hv_li : LinearIndependent ℝ v :=
        ha.comp _ fun s₁ s₂ hs ↦ Fin.ext (by simpa [Fin.ext_iff] using hs)
      have hv_sub : Set.range v ⊆ W := fun _ ⟨s, hs⟩ ↦ hs ▸
        hall ⟨s.val, Nat.lt_of_lt_of_le s.isLt hm⟩ (Fin.le_def.mpr (Nat.lt_succ_iff.mp s.isLt))
      have hW_eq : W = Submodule.span ℝ
          (Set.range fun s : Fin m ↦ (b ⟨s.val, s.isLt.trans hm⟩ : E)) := by
        dsimp [W]; congr 1; ext x; simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
        exact ⟨fun ⟨k, hk, hkx⟩ ↦ ⟨⟨k.val, hk⟩, hkx⟩,
          fun ⟨s, hsx⟩ ↦ ⟨⟨s.val, s.isLt.trans hm⟩, Fin.lt_def.mpr s.isLt, hsx⟩⟩
      have hcard_le := Submodule.finrank_mono (Submodule.span_le.mpr hv_sub)
      have hW_dim : Module.finrank ℝ W ≤ m := by
        rw [hW_eq]; simpa [Set.finrank] using finrank_range_le_card (R := ℝ)
          (fun s : Fin m ↦ (b ⟨s.val, s.isLt.trans hm⟩ : E))
      rw [finrank_span_eq_card hv_li, Fintype.card_fin] at hcard_le; omega
    have har_norm : ‖a r‖ ≤ successiveMin L B₁ idx := by
      rw [← gauge_closedBall_one (a r), (haL r).2]; exact monotone_successiveMin L h0B₁ hr_le
    let c : Fin (Module.finrank ℝ E) → ℤ := fun j ↦ b.repr ⟨a r, (haL r).1⟩ j
    have har_sum : a r = ∑ j : Fin (Module.finrank ℝ E), c j • (b j : E) := by
      change L.subtype ⟨a r, (haL r).1⟩ = _; rw [← b.sum_repr ⟨a r, (haL r).1⟩, map_sum]; simp [c]
    set g : ℕ := (Finset.Ici idx).gcd (fun j ↦ (c j).natAbs)
    have hg_ne : g ≠ 0 := fun hg0 ↦ har_notMem <| by
      rw [har_sum]; refine Submodule.sum_mem W fun j _ ↦ ?_
      by_cases hj : idx ≤ j
      · have hdvd : g ∣ (c j).natAbs := Finset.gcd_dvd (Finset.mem_Ici.mpr hj)
        rw [hg0, Nat.zero_dvd, Int.natAbs_eq_zero] at hdvd; simp [hdvd]
      · rw [← Int.cast_smul_eq_zsmul ℝ (c j)]
        exact W.smul_mem _ (Submodule.subset_span ⟨j, not_le.mp hj, rfl⟩)
    rcases (Nat.one_le_iff_ne_zero.mpr hg_ne).eq_or_lt with hg1 | hg2
    · have h := hb idx c hg1.symm; rw [← har_sum] at h
      exact (h.trans har_norm).trans
        (le_mul_of_one_le_left (successiveMin_nonneg L B₁ idx) (le_max_left _ _))
    · have hg_pos : 0 < g := by omega
      have hgR_pos : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos
      let q : Fin (Module.finrank ℝ E) → ℤ := fun k ↦ round ((c k : ℝ) / (g : ℝ))
      let d_vec : Fin (Module.finrank ℝ E) → ℤ := fun j ↦ if j < idx then q j else c j / (g : ℤ)
      have hgd : ∀ j : Fin (Module.finrank ℝ E), idx ≤ j → (g : ℤ) * (c j / (g : ℤ)) = c j :=
        fun j hj ↦ Int.mul_ediv_cancel'
          (Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_Ici.mpr hj)))
      have hd_gcd : (Finset.Ici idx).gcd (fun j ↦ (d_vec j).natAbs) = 1 := by
        set h := (Finset.Ici idx).gcd (fun j ↦ (d_vec j).natAbs)
        have hmul : g * h ∣ g * 1 := by
          rw [mul_one]; refine Finset.dvd_gcd fun j hj ↦ ?_
          have hij : idx ≤ j := Finset.mem_Ici.mp hj
          have heq : (c j).natAbs = g * (d_vec j).natAbs := by
            simp only [d_vec, not_lt.mpr hij, ↓reduceIte]
            conv_lhs => rw [← hgd j hij]
            rw [Int.natAbs_mul, Int.natAbs_natCast]
          rw [heq]; exact Nat.mul_dvd_mul_left g (Finset.gcd_dvd hj)
        exact Nat.eq_one_of_dvd_one ((Nat.mul_dvd_mul_iff_left hg_pos).mp hmul)
      have hd_sum : ∑ j : Fin (Module.finrank ℝ E), d_vec j • (b j : E) =
          (1 / (g : ℝ)) • a r +
            ∑ k ∈ Finset.Iio idx, ((q k : ℝ) - (c k : ℝ) / (g : ℝ)) • (b k : E) := by
        rw [har_sum, Finset.smul_sum]
        have hsplit : ∑ k ∈ Finset.Iio idx, ((q k : ℝ) - (c k : ℝ) / (g : ℝ)) • (b k : E) =
            ∑ j : Fin (Module.finrank ℝ E),
              (if j < idx then (q j : ℝ) - (c j : ℝ) / (g : ℝ) else 0) • (b j : E) :=
          (Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_Iio.mp hk]).trans
            (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
              by simp [Finset.mem_Iio.not.mp hj])
        rw [hsplit, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Int.cast_smul_eq_zsmul ℝ (d_vec j), ← Int.cast_smul_eq_zsmul ℝ (c j), smul_smul,
          ← add_smul]; congr 1
        by_cases hj : j < idx
        · simp only [d_vec, hj, ↓reduceIte]; ring
        · have hij : idx ≤ j := not_lt.mp hj
          have hdiv : ((c j / (g : ℤ) : ℤ) : ℝ) = (c j : ℝ) / (g : ℝ) := by
            rw [eq_div_iff hgR_pos.ne', mul_comm, ← Int.cast_natCast g, ← Int.cast_mul, hgd j hij]
          simp only [d_vec, hj, ↓reduceIte, hdiv, add_zero]; ring
      have hterm1 : ‖(1 / (g : ℝ)) • a r‖ ≤ (1 / 2 : ℝ) * successiveMin L B₁ idx := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul (one_div_le_one_div_of_le zero_lt_two (by exact_mod_cast hg2))
          har_norm (norm_nonneg _) (by norm_num)
      have hterm2 : ‖∑ k ∈ Finset.Iio idx, ((q k : ℝ) - (c k : ℝ) / (g : ℝ)) • (b k : E)‖ ≤
          (1 / 2 : ℝ) * (∑ k ∈ Finset.range m, (3 / 2 : ℝ) ^ k) * successiveMin L B₁ idx := by
        calc ‖∑ k ∈ Finset.Iio idx, ((q k : ℝ) - (c k : ℝ) / (g : ℝ)) • (b k : E)‖
            ≤ ∑ k ∈ Finset.Iio idx, ‖((q k : ℝ) - (c k : ℝ) / (g : ℝ)) • (b k : E)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.Iio idx,
                (1 / 2 : ℝ) * ((3 / 2 : ℝ) ^ (k : ℕ) * successiveMin L B₁ idx) :=
              Finset.sum_le_sum fun k hk ↦ by
                have hk_lt : (k : ℕ) < m := Fin.lt_def.mp (Finset.mem_Iio.mp hk)
                rw [norm_smul, Real.norm_eq_abs]
                have hround : |(q k : ℝ) - (c k : ℝ) / (g : ℝ)| ≤ 1 / 2 := by
                  rw [abs_sub_comm]; exact abs_sub_round ((c k : ℝ) / (g : ℝ))
                have hbk : ‖(b k : E)‖ ≤ (3 / 2 : ℝ) ^ (k : ℕ) * successiveMin L B₁ idx :=
                  (ih k.val hk_lt k.isLt).trans <| mul_le_mul
                      (max_one_three_halves_pow_sub_half_le k.val)
                    (monotone_successiveMin L h0B₁ (Fin.le_of_lt (Finset.mem_Iio.mp hk)))
                    (successiveMin_nonneg L B₁ k) (by positivity)
                exact mul_le_mul hround hbk (norm_nonneg _) (by norm_num)
          _ = (1 / 2 : ℝ) * (∑ k ∈ Finset.range m, (3 / 2 : ℝ) ^ k) * successiveMin L B₁ idx := by
              let φ : Fin m ↪ Fin (Module.finrank ℝ E) :=
                ⟨fun s ↦ ⟨s.val, s.isLt.trans hm⟩,
                  fun s₁ s₂ hs ↦ Fin.ext (by simpa [Fin.ext_iff] using hs)⟩
              have hφ_val : ∀ s : Fin m, (φ s).val = s.val := fun _ ↦ rfl
              have hIio_eq : Finset.Iio idx = Finset.map φ Finset.univ := by
                ext k; simp only [Finset.mem_Iio, Finset.mem_map, Finset.mem_univ, true_and]
                exact ⟨fun hk ↦ ⟨⟨k.val, hk⟩, Fin.ext rfl⟩, fun ⟨s, hs⟩ ↦ hs ▸ Fin.lt_def.mpr
                    s.isLt⟩
              rw [hIio_eq, Finset.sum_map, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum,
                Finset.sum_mul]
              exact Finset.sum_congr rfl fun s _ ↦ by rw [hφ_val]; ring
      calc ‖(b idx : E)‖
          ≤ ‖∑ j : Fin (Module.finrank ℝ E), d_vec j • (b j : E)‖ := hb idx d_vec hd_gcd
        _ ≤ ‖(1 / (g : ℝ)) • a r‖ +
              ‖∑ k ∈ Finset.Iio idx, ((q k : ℝ) - (c k : ℝ) / (g : ℝ)) • (b k : E)‖ := by
            rw [hd_sum]; exact norm_add_le _ _
        _ ≤ (1 / 2 : ℝ) * successiveMin L B₁ idx +
              (1 / 2 : ℝ) * (∑ k ∈ Finset.range m, (3 / 2 : ℝ) ^ k) * successiveMin L B₁ idx :=
            add_le_add hterm1 hterm2
        _ = ((3 / 2 : ℝ) ^ m - 1 / 2) * successiveMin L B₁ idx := by
            rw [← add_mul, half_add_half_sum_three_halves_pow m]
        _ ≤ max 1 ((3 / 2 : ℝ) ^ m - 1 / 2) * successiveMin L B₁ idx :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (successiveMin_nonneg L B₁ idx)

/-- **Mahler's `(3 / 2)^i` successive-minima bound (normed-space form)**: for a full discrete
lattice `L` in a finite-dimensional real normed space `E` and any Minkowski-reduced `ℤ`-basis `b`
of `L`, `‖(b i : E)‖ ≤ (3 / 2)^i * successiveMin L B₁ i` for every `i`. -/
theorem IsMinkowskiBasis.norm_le_three_halves_pow_mul_successiveMin_closedBall {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L] {b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L}
    (hb : IsMinkowskiBasis b) (i : Fin (Module.finrank ℝ E)) :
    ‖(b i : E)‖ ≤
      (3 / 2 : ℝ) ^ (i : ℕ) * successiveMin L (ConvexBody.closedBall (0 : E) 1 zero_le_one) i :=
  (hb.norm_le_max_mul_successiveMin_closedBall i).trans <|
    mul_le_mul_of_nonneg_right (max_one_three_halves_pow_sub_half_le i.val)
      (successiveMin_nonneg L _ i)

end NormedMahler

section EuclideanMahler

variable {d : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology L] [IsZLattice ℝ L]

private lemma euclideanUnitBall_eq_closedBall_one (d : ℕ) :
    ConvexBody.euclideanUnitBall d =
      ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 zero_le_one :=
  SetLike.coe_injective (by rw [ConvexBody.coe_euclideanUnitBall, ConvexBody.coe_closedBall])

/-- In `EuclideanSpace ℝ (Fin d)` (`0 < d`), the `0`-th vector of any Minkowski-reduced `ℤ`-basis
`b : Module.Basis (Fin d) ℤ L` attains the `0`-th Euclidean successive minimum:
`‖(b ⟨0, hd⟩ : EuclideanSpace ℝ (Fin d))‖ = successiveMin L (euclideanUnitBall d) ⟨0, _⟩`. -/
theorem IsMinkowskiBasis.norm_zero_eq_successiveMin {b : Module.Basis (Fin d) ℤ L}
    (hb : IsMinkowskiBasis b) (hd : 0 < d) :
    ‖(b ⟨0, hd⟩ : EuclideanSpace ℝ (Fin d))‖ =
      successiveMin L (ConvexBody.euclideanUnitBall d) ⟨0, by simp [hd]⟩ := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  let b' := b.reindex (finCongr hfin.symm)
  have hb' : IsMinkowskiBasis b' := (isMinkowskiBasis_reindex_finCongr b hfin.symm).mpr hb
  have h0 : b' ⟨0, by simp [hd]⟩ = b ⟨0, hd⟩ := by simp [b']
  rw [← h0, euclideanUnitBall_eq_closedBall_one]
  exact hb'.norm_zero_eq_successiveMin_closedBall (by simp [hd])

/-- **Mahler's sharp successive-minima bound in Euclidean space**: for any Minkowski-reduced
`ℤ`-basis `b : Module.Basis (Fin d) ℤ L` of a full discrete lattice `L` in
`EuclideanSpace ℝ (Fin d)`,
`‖(b i : EuclideanSpace ℝ (Fin d))‖ ≤ max 1 ((3 / 2)^i - 1 / 2) * successiveMin L B_d i`. -/
theorem IsMinkowskiBasis.norm_le_max_mul_successiveMin {b : Module.Basis (Fin d) ℤ L}
    (hb : IsMinkowskiBasis b) (i : Fin d) :
    ‖(b i : EuclideanSpace ℝ (Fin d))‖ ≤ max 1 ((3 / 2 : ℝ) ^ (i : ℕ) - 1 / 2) *
      successiveMin L (ConvexBody.euclideanUnitBall d) ⟨i, by simp⟩ := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  let b' := b.reindex (finCongr hfin.symm)
  have hb' : IsMinkowskiBasis b' := (isMinkowskiBasis_reindex_finCongr b hfin.symm).mpr hb
  have hi : b' ⟨i, by simp⟩ = b i := by simp [b']
  rw [← hi, euclideanUnitBall_eq_closedBall_one]
  exact hb'.norm_le_max_mul_successiveMin_closedBall ⟨i, by simp⟩

/-- **Mahler's `(3 / 2)^i` successive-minima bound in Euclidean space**: for any Minkowski-reduced
`ℤ`-basis `b : Module.Basis (Fin d) ℤ L` of a full discrete lattice `L` in
`EuclideanSpace ℝ (Fin d)`,
`‖(b i : EuclideanSpace ℝ (Fin d))‖ ≤ (3 / 2)^i * successiveMin L (euclideanUnitBall d) i`. -/
theorem IsMinkowskiBasis.norm_le_three_halves_pow_mul_successiveMin {b : Module.Basis (Fin d) ℤ L}
    (hb : IsMinkowskiBasis b) (i : Fin d) :
    ‖(b i : EuclideanSpace ℝ (Fin d))‖ ≤ (3 / 2 : ℝ) ^ (i : ℕ) *
      successiveMin L (ConvexBody.euclideanUnitBall d) ⟨i, by simp⟩ :=
  (hb.norm_le_max_mul_successiveMin i).trans <|
    mul_le_mul_of_nonneg_right (max_one_three_halves_pow_sub_half_le i.val)
      (successiveMin_nonneg L _ _)

/-- **Euclidean covolume product bound for Minkowski-reduced bases**: for any Minkowski-reduced
`ℤ`-basis `b` of a full discrete lattice `L` in `EuclideanSpace ℝ (Fin d)`,
`∏ i : Fin d, ‖(b i : ℝ^d)‖ ≤ ((3 / 2)^(d * (d - 1) / 2) * (√d)^d) * covolume L volume`. -/
theorem IsMinkowskiBasis.prod_norm_le_mul_covolume {b : Module.Basis (Fin d) ℤ L}
    (hb : IsMinkowskiBasis b) :
    ∏ i : Fin d, ‖(b i : EuclideanSpace ℝ (Fin d))‖ ≤
      ((3 / 2 : ℝ) ^ (d * (d - 1) / 2) * (Real.sqrt d) ^ d) * covolume L volume := by
  set B := ConvexBody.euclideanUnitBall d
  have hmink := prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume L volume (K := B)
    (fun _ hx ↦ ConvexBody.neg_mem_euclideanUnitBall hx)
  have hcube : (2 / Real.sqrt d) ^ d ≤ volume.real (B : Set (EuclideanSpace ℝ (Fin d))) :=
    ConvexBody.two_div_sqrt_pow_le_volume_real_euclideanUnitBall d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [finrank_euclideanSpace_fin] at hmink
    have hmink0 : volume.real (B : Set (EuclideanSpace ℝ (Fin 0))) ≤ covolume L volume := by
      simpa using hmink
    have hcube0 : (1 : ℝ) ≤ volume.real (B : Set (EuclideanSpace ℝ (Fin 0))) := by
      simpa using hcube
    simpa using hcube0.trans hmink0
  · have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    have hprod_reindex :
        (∏ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))), successiveMin L B j) =
          ∏ i : Fin d, successiveMin L B ⟨i, by simp⟩ :=
      (Equiv.prod_comp (finCongr hfin.symm) (fun j ↦ successiveMin L B j)).symm
    have hprod_ball :
        (∏ i : Fin d, successiveMin L B ⟨i, by simp⟩) * (2 / Real.sqrt d) ^ d ≤
          2 ^ d * covolume L volume := by
      calc (∏ i : Fin d, successiveMin L B ⟨i, by simp⟩) * (2 / Real.sqrt d) ^ d
          ≤ (∏ i : Fin d, successiveMin L B ⟨i, by simp⟩) *
              volume.real (B : Set (EuclideanSpace ℝ (Fin d))) :=
            mul_le_mul_of_nonneg_left hcube
              (Finset.prod_nonneg fun i _ ↦ successiveMin_nonneg L B _)
        _ = (∏ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))), successiveMin L B j) *
              volume.real (B : Set (EuclideanSpace ℝ (Fin d))) := by rw [hprod_reindex]
        _ ≤ 2 ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) * covolume L volume := hmink
        _ = 2 ^ d * covolume L volume := by rw [hfin]
    have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
    have hprod_min :
        ∏ i : Fin d, successiveMin L B ⟨i, by simp⟩ ≤ (Real.sqrt d) ^ d * covolume L volume := by
      have hmul := mul_le_mul_of_nonneg_right hprod_ball
        (by positivity : 0 ≤ (Real.sqrt d / 2) ^ d)
      have hcancel : (2 / Real.sqrt d) ^ d * (Real.sqrt d / 2) ^ d = 1 := by
        rw [← mul_pow, div_mul_div_cancel₀ hsqrt_pos.ne', div_self two_ne_zero, one_pow]
      have hrhs : 2 ^ d * covolume L volume * (Real.sqrt d / 2) ^ d =
          (Real.sqrt d) ^ d * covolume L volume := by rw [div_pow]; field_simp
      rwa [mul_assoc, hcancel, mul_one, hrhs] at hmul
    have hpow_prod : ∏ i : Fin d, (3 / 2 : ℝ) ^ (i : ℕ) = (3 / 2 : ℝ) ^ (d * (d - 1) / 2) := by
      rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) d,
        Finset.sum_range_id]
    calc ∏ i : Fin d, ‖(b i : EuclideanSpace ℝ (Fin d))‖
        ≤ ∏ i : Fin d, ((3 / 2 : ℝ) ^ (i : ℕ) * successiveMin L B ⟨i, by simp⟩) :=
          Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _)
            fun i _ ↦ hb.norm_le_three_halves_pow_mul_successiveMin i
      _ = (∏ i : Fin d, (3 / 2 : ℝ) ^ (i : ℕ)) *
            ∏ i : Fin d, successiveMin L B ⟨i, by simp⟩ := Finset.prod_mul_distrib
      _ ≤ (3 / 2 : ℝ) ^ (d * (d - 1) / 2) * ((Real.sqrt d) ^ d * covolume L volume) := by
          rw [hpow_prod]; exact mul_le_mul_of_nonneg_left hprod_min (by positivity)
      _ = ((3 / 2 : ℝ) ^ (d * (d - 1) / 2) * (Real.sqrt d) ^ d) * covolume L volume :=
          (mul_assoc _ _ _).symm

/-- **Individual vector upper bound from a uniform norm lower bound**: if `b` is a
Minkowski-reduced `ℤ`-basis of `L ⊆ EuclideanSpace ℝ (Fin d)` and `0 < c ≤ ‖(b j : ℝ^d)‖` for every
`j`, then each `‖(b i : ℝ^d)‖` is bounded above by
`((3 / 2)^(d * (d - 1) / 2) * (√d)^d / c^(d - 1)) * covolume L volume`. -/
theorem IsMinkowskiBasis.norm_le_mul_covolume_of_forall_le_norm {b : Module.Basis (Fin d) ℤ L}
    (hb : IsMinkowskiBasis b) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ j : Fin d, c ≤ ‖(b j : EuclideanSpace ℝ (Fin d))‖) (i : Fin d) :
    ‖(b i : EuclideanSpace ℝ (Fin d))‖ ≤
      ((3 / 2 : ℝ) ^ (d * (d - 1) / 2) * (Real.sqrt d) ^ d / c ^ (d - 1)) *
        covolume L volume := by
  have herase_card : (Finset.univ.erase i).card = d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have herase_ge : c ^ (d - 1) ≤ ∏ j ∈ Finset.univ.erase i, ‖(b j : EuclideanSpace ℝ (Fin d))‖ :=
    (by rw [Finset.prod_const, herase_card] : c ^ (d - 1) = ∏ _j ∈ Finset.univ.erase i, c).trans_le
      (Finset.prod_le_prod₀ (fun _ _ ↦ hc.le) fun j _ ↦ hlow j)
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc (d - 1))]
  calc ‖(b i : EuclideanSpace ℝ (Fin d))‖ * c ^ (d - 1)
      ≤ ‖(b i : EuclideanSpace ℝ (Fin d))‖ *
          ∏ j ∈ Finset.univ.erase i, ‖(b j : EuclideanSpace ℝ (Fin d))‖ :=
        mul_le_mul_of_nonneg_left herase_ge (norm_nonneg _)
    _ = ∏ j : Fin d, ‖(b j : EuclideanSpace ℝ (Fin d))‖ :=
        Finset.mul_prod_erase Finset.univ
          (fun j : Fin d ↦ ‖(b j : EuclideanSpace ℝ (Fin d))‖) (Finset.mem_univ i)
    _ ≤ ((3 / 2 : ℝ) ^ (d * (d - 1) / 2) * (Real.sqrt d) ^ d) * covolume L volume :=
        hb.prod_norm_le_mul_covolume

end EuclideanMahler

end MahlerBound

/-! ## Concrete Planar Positive and Negative Witnesses on `ℤ² ⊆ ℝ²` -/

section PlanarWitnesses

/-- The standard orthonormal `ℤ`-basis `(e_0, …, e_{n-1})` of `ZLattice.stdEuclideanLattice n`. -/
noncomputable def stdEuclideanBasis (n : ℕ) : Module.Basis (Fin n) ℤ (stdEuclideanLattice n) :=
  (Module.Basis.span
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent.restrict_scalars' ℤ)).map
    (LinearEquiv.ofEq _ _ (by rw [stdEuclideanLattice_def, OrthonormalBasis.coe_toBasis]))

/-- Definitional unfolding of `ZLattice.stdEuclideanBasis`. -/
theorem stdEuclideanBasis_def (n : ℕ) :
    stdEuclideanBasis n =
      (Module.Basis.span
          ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent.restrict_scalars' ℤ)).map
        (LinearEquiv.ofEq _ _
          (by rw [stdEuclideanLattice_def, OrthonormalBasis.coe_toBasis])) := by rfl

/-- Evaluating `ZLattice.stdEuclideanBasis n` at index `i` yields `EuclideanSpace.single i 1`. -/
@[simp, grind =]
theorem coe_stdEuclideanBasis_apply (n : ℕ) (i : Fin n) :
    ((stdEuclideanBasis n i : stdEuclideanLattice n) : EuclideanSpace ℝ (Fin n)) =
      EuclideanSpace.single i 1 := by
  rw [stdEuclideanBasis_def, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.coe_span_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]

/-- The standard orthonormal `ℤ`-basis `(e_0, e_1)` of `ZLattice.stdPlanarLattice` (`ℤ²`). -/
noncomputable abbrev stdPlanarBasis : Module.Basis (Fin 2) ℤ stdPlanarLattice :=
  stdEuclideanBasis 2

/-- The standard orthonormal `ℤ`-basis of `ℤⁿ ⊆ EuclideanSpace ℝ (Fin n)` is Minkowski-reduced in
every dimension `n`. -/
theorem isMinkowskiBasis_stdEuclideanBasis (n : ℕ) : IsMinkowskiBasis (stdEuclideanBasis n) := by
  rw [isMinkowskiBasis_iff]; intro i c hgcd
  obtain ⟨j₀, -, hj₀_ne⟩ : ∃ j ∈ Finset.Ici i, c j ≠ 0 := by
    by_contra! hall
    have hdvd0 : 0 ∣ (Finset.Ici i).gcd (fun j ↦ (c j).natAbs) :=
      Finset.dvd_gcd fun j hj ↦ by simp [hall j hj]
    rw [Nat.zero_dvd] at hdvd0; omega
  set v : EuclideanSpace ℝ (Fin n) :=
    ∑ j : Fin n, c j • ((stdEuclideanBasis n j : stdEuclideanLattice n) : EuclideanSpace ℝ (Fin n))
  have hv_coord : v j₀ = (c j₀ : ℝ) := by simp [v, Pi.single_apply]
  have hv_sq : (1 : ℝ) ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hc_sq : (1 : ℝ) ≤ (c j₀ : ℝ) ^ 2 := by
      exact_mod_cast (by nlinarith [Int.one_le_abs hj₀_ne, sq_abs (c j₀)] : (1 : ℤ) ≤ c j₀ ^ 2)
    exact hc_sq.trans ((by rw [hv_coord, Real.norm_eq_abs, sq_abs] :
      (c j₀ : ℝ) ^ 2 = ‖v j₀‖ ^ 2).trans_le
        (Finset.single_le_sum (f := fun k : Fin n ↦ ‖v k‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ j₀)))
  have hv_norm : (1 : ℝ) ≤ ‖v‖ := by nlinarith [norm_nonneg v]
  rwa [coe_stdEuclideanBasis_apply, PiLp.norm_single, norm_one]

/-- **Positive planar witness**: the standard orthonormal `ℤ`-basis `(e_0, e_1)` of
`ZLattice.stdPlanarLattice` (`ℤ² ⊆ EuclideanSpace ℝ (Fin 2)`) is Minkowski-reduced. -/
theorem isMinkowskiBasis_stdPlanarBasis : IsMinkowskiBasis stdPlanarBasis :=
  isMinkowskiBasis_stdEuclideanBasis 2

/-- Explicit unimodular shear `x ↦ (x_0 + 2 x_1, x_1)` on `Fin 2 → ℤ`. -/
def planarShearEquiv : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun x i := if i = 0 then x 0 + 2 * x 1 else x 1
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add, add_left_comm, add_assoc]
  map_smul' r x := by ext i; fin_cases i <;> simp [mul_add, mul_left_comm]
  invFun y i := if i = 0 then y 0 - 2 * y 1 else y 1
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp

/-- Definitional unfolding of `ZLattice.planarShearEquiv`. -/
theorem planarShearEquiv_def :
    (planarShearEquiv : (Fin 2 → ℤ) → (Fin 2 → ℤ)) =
      fun x i ↦ if i = 0 then x 0 + 2 * x 1 else x 1 := by rfl

/-- Coordinate evaluation of `ZLattice.planarShearEquiv`. -/
@[simp, grind =]
theorem planarShearEquiv_apply (x : Fin 2 → ℤ) (i : Fin 2) :
    planarShearEquiv x i = if i = 0 then x 0 + 2 * x 1 else x 1 := by rfl

/-- Coordinate evaluation of `ZLattice.planarShearEquiv.symm`. -/
@[simp, grind =]
theorem planarShearEquiv_symm_apply (y : Fin 2 → ℤ) (i : Fin 2) :
    planarShearEquiv.symm y i = if i = 0 then y 0 - 2 * y 1 else y 1 := by rfl

/-- The unimodular shear `ℤ`-basis `(e_0, 2 e_0 + e_1)` of `ZLattice.stdPlanarLattice` (`ℤ²`). -/
noncomputable def planarShearBasis : Module.Basis (Fin 2) ℤ stdPlanarLattice :=
  stdPlanarBasis.map
    (stdPlanarBasis.equivFun.trans (planarShearEquiv.trans stdPlanarBasis.equivFun.symm))

/-- Definitional unfolding of `ZLattice.planarShearBasis`. -/
theorem planarShearBasis_def :
    planarShearBasis =
      stdPlanarBasis.map
        (stdPlanarBasis.equivFun.trans (planarShearEquiv.trans stdPlanarBasis.equivFun.symm)) := by
  rfl

/-- The `0`-th vector of `ZLattice.planarShearBasis` is `e_0`. -/
@[simp, grind =]
theorem coe_planarShearBasis_zero :
    ((planarShearBasis 0 : stdPlanarLattice) : EuclideanSpace ℝ (Fin 2)) =
      EuclideanSpace.single 0 1 := by
  rw [planarShearBasis_def, Module.Basis.map_apply, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, Module.Basis.equivFun_apply, Module.Basis.repr_self,
    Module.Basis.equivFun_symm_apply, Fin.sum_univ_two]
  simp

/-- The `1`-st vector of `ZLattice.planarShearBasis` is `2 • e_0 + e_1`. -/
@[simp, grind =]
theorem coe_planarShearBasis_one :
    ((planarShearBasis 1 : stdPlanarLattice) : EuclideanSpace ℝ (Fin 2)) =
      (2 : ℝ) • EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 := by
  rw [planarShearBasis_def, Module.Basis.map_apply, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, Module.Basis.equivFun_apply, Module.Basis.repr_self,
    Module.Basis.equivFun_symm_apply, Fin.sum_univ_two]
  simp [two_smul]

/-- **Negative planar witness**: the unimodular shear `ℤ`-basis `(e_0, 2 e_0 + e_1)` of
`ZLattice.stdPlanarLattice` (`ℤ² ⊆ EuclideanSpace ℝ (Fin 2)`) is not Minkowski-reduced. -/
theorem not_isMinkowskiBasis_planarShearBasis : ¬ IsMinkowskiBasis planarShearBasis := by
  rw [isMinkowskiBasis_iff]; intro h
  let c : Fin 2 → ℤ := fun j ↦ if j = 0 then -2 else 1
  have hIci : Finset.Ici (1 : Fin 2) = {1} := by ext j; fin_cases j <;> decide
  have hgcd : (Finset.Ici (1 : Fin 2)).gcd (fun j ↦ (c j).natAbs) = 1 := by
    rw [hIci, Finset.gcd_singleton]; rfl
  have hle := h 1 c hgcd
  have hsum : ∑ j : Fin 2, c j •
        ((planarShearBasis j : stdPlanarLattice) : EuclideanSpace ℝ (Fin 2)) =
      EuclideanSpace.single 1 1 := by
    rw [Fin.sum_univ_two, coe_planarShearBasis_zero, coe_planarShearBasis_one]
    ext k; fin_cases k <;> simp [c]
  rw [hsum, PiLp.norm_single, norm_one] at hle
  have hlhs_sq :
      ‖((planarShearBasis 1 : stdPlanarLattice) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 5 := by
    rw [coe_planarShearBasis_one, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
    simp; norm_num
  nlinarith [norm_nonneg ((planarShearBasis 1 : stdPlanarLattice) : EuclideanSpace ℝ (Fin 2))]

/-- Nontrivial positive witness on `ZLattice.stdPlanarLattice` (`ℤ²`). -/
theorem exists_isMinkowskiBasis_stdPlanarLattice :
    ∃ b : Module.Basis (Fin 2) ℤ stdPlanarLattice, IsMinkowskiBasis b :=
  ⟨stdPlanarBasis, isMinkowskiBasis_stdPlanarBasis⟩

/-- Nontrivial negative witness on `ZLattice.stdPlanarLattice` (`ℤ²`). -/
theorem exists_not_isMinkowskiBasis_stdPlanarLattice :
    ∃ b : Module.Basis (Fin 2) ℤ stdPlanarLattice, ¬ IsMinkowskiBasis b :=
  ⟨planarShearBasis, not_isMinkowskiBasis_planarShearBasis⟩

end PlanarWitnesses

end ZLattice

end
