module

public import PaperLib.Analysis.MvPolynomial.TorusGelfond.Basic

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Boyd Height, Continuous Torus Equidistribution, and Kronecker Substitution

Lattice Boyd height $\beta(r) \in \mathbb{N}_\infty$ of integer exponent vectors
$r \in \mathbb{Z}^\sigma$, directed Boyd-height filters, Boyd's continuous torus equidistribution
theorem along monomial curves $\theta \mapsto r \cdot \theta$ in `UnitAddTorus σ`, and univariate
Kronecker / power substitutions $X_i \mapsto X^{r_i}$ preserving monomial supports and coefficient
supremum norms above the exponent diameter threshold.

## Main declarations

* `MvPolynomial.intVecSupNorm`, `MvPolynomial.boydHeight`, `MvPolynomial.geomIntVec`:
  $\ell^\infty$ lattice norm on $\mathbb{Z}^\sigma$, Boyd height $\beta(r)$, reindexing and
  absolute-value invariance, finiteness for $\lvert\sigma\rvert \ge 2$, and geometric base-$b$
  witnesses `MvPolynomial.boydHeight_geomIntVec_eq` and `MvPolynomial.exists_pos_le_boydHeight`.
* `MvPolynomial.boydHeightFilter`, `MvPolynomial.boydHeightPosFilter`,
  `MvPolynomial.boydHeightNatPosFilter`: countable principal-infimum filters with `Filter.NeBot`
  instances and metric `Filter.Tendsto` characterizations.
* `MvPolynomial.unitAddCircleCurve`, `MvPolynomial.integral_mFourier_unitAddCircleCurve_eq_zero`,
  `MvPolynomial.tendsto_integral_unitAddCircle_of_continuous`,
  `MvPolynomial.tendsto_integral_unitAddCircle_of_continuous_real`: character vanishing below
  $\beta(r)$ and Boyd's continuous equidistribution theorem on `UnitAddTorus σ`.
* `MvPolynomial.kroneckerSubst`, `MvPolynomial.eval_fourier_kroneckerSubst`,
  `MvPolynomial.expDiameter`, `MvPolynomial.injOn_support_dot_of_boydHeight`,
  `MvPolynomial.card_support_kroneckerSubst`, `MvPolynomial.kroneckerSubst_ne_zero`,
  `MvPolynomial.sup_nnnorm_coeff_kroneckerSubst`: Kronecker substitution, circle evaluation,
  support bijection, non-vanishing, and coefficient supremum norm preservation.

## References

* Wayne Aitken, Kimberly Ayers, Hanson Smith, *General Boyd-Lawton Theorems with Multivariable
  Limits*, arXiv:2508.05910 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open MeasureTheory AddCircle UnitAddTorus
open scoped ENNReal NNReal Topology

namespace MvPolynomial

/-! ### Integer vector supremum norm and lattice Boyd height -/

section IntVecSupNorm
variable {σ : Type*} [Fintype σ]

/-- Coordinatewise $\ell^\infty$ norm $\sup_{i \in \sigma} \lvert v_i \rvert$ on `σ → ℤ`. -/
def intVecSupNorm (v : σ → ℤ) : ℕ := Finset.univ.sup fun i ↦ (v i).natAbs

/-- Defining formula for `MvPolynomial.intVecSupNorm`. -/
theorem intVecSupNorm_def (v : σ → ℤ) :
    intVecSupNorm v = Finset.univ.sup fun i ↦ (v i).natAbs := rfl

theorem intVecSupNorm_le_iff {v : σ → ℤ} {N : ℕ} :
    intVecSupNorm v ≤ N ↔ ∀ i, (v i).natAbs ≤ N :=
  Finset.sup_le_iff.trans ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

@[simp, grind =] theorem intVecSupNorm_zero : intVecSupNorm (0 : σ → ℤ) = 0 := by
  simp [intVecSupNorm]

@[simp, grind =] theorem intVecSupNorm_neg (v : σ → ℤ) :
    intVecSupNorm (-v) = intVecSupNorm v := by simp [intVecSupNorm]

/-- Every coordinate `natAbs` is bounded above by `intVecSupNorm v`. -/
theorem natAbs_le_intVecSupNorm (v : σ → ℤ) (i : σ) : (v i).natAbs ≤ intVecSupNorm v :=
  Finset.le_sup (f := fun j ↦ (v j).natAbs) (Finset.mem_univ i)

/-- Every coordinate absolute value `|v i|` is bounded above by `(intVecSupNorm v : ℤ)`. -/
theorem abs_le_intVecSupNorm (v : σ → ℤ) (i : σ) : |v i| ≤ (intVecSupNorm v : ℤ) :=
  (Int.natCast_natAbs (v i)).symm.trans_le (Nat.cast_le.mpr (natAbs_le_intVecSupNorm v i))

@[simp, grind =] theorem intVecSupNorm_eq_zero_iff {v : σ → ℤ} :
    intVecSupNorm v = 0 ↔ v = 0 := by
  rw [← Nat.le_zero, intVecSupNorm_le_iff]
  exact ⟨fun h ↦ funext fun i ↦ Int.natAbs_eq_zero.mp (Nat.le_zero.mp (h i)), fun h ↦ by simp [h]⟩

/-- Any nonzero integer vector `v : σ → ℤ` satisfies `1 ≤ intVecSupNorm v`. -/
theorem one_le_intVecSupNorm_of_ne_zero {v : σ → ℤ} (hv : v ≠ 0) : 1 ≤ intVecSupNorm v :=
  Nat.one_le_iff_ne_zero.mpr (mt intVecSupNorm_eq_zero_iff.mp hv)

end IntVecSupNorm

section BoydHeight
variable {σ : Type*} [Fintype σ]

/-- The lattice Boyd height $\beta(r) \in \mathbb{N}_\infty$ of $r \in \mathbb{Z}^\sigma$,
defined as the infimum of $\lVert v \rVert_\infty$ over all nonzero $v \in \mathbb{Z}^\sigma$
orthogonal to $r$ (with $\beta(r) = \top$ when no such relation exists). -/
def boydHeight (r : σ → ℤ) : ℕ∞ :=
  sInf { (intVecSupNorm v : ℕ∞) | (v : σ → ℤ) (_ : v ≠ 0) (_ : ∑ i, v i * r i = 0) }

/-- Defining formula for `MvPolynomial.boydHeight`. -/
theorem boydHeight_def (r : σ → ℤ) :
    boydHeight r =
      sInf { (intVecSupNorm v : ℕ∞) | (v : σ → ℤ) (_ : v ≠ 0) (_ : ∑ i, v i * r i = 0) } := rfl

/-- Any nonzero relation `∑ i, v i * r i = 0` bounds `boydHeight r` above by `intVecSupNorm v`. -/
theorem boydHeight_le_of_dot_eq_zero {r v : σ → ℤ} (hv : v ≠ 0) (hdot : ∑ i, v i * r i = 0) :
    boydHeight r ≤ intVecSupNorm v := sInf_le ⟨v, hv, hdot, rfl⟩

theorem le_boydHeight_iff_forall {r : σ → ℤ} {a : ℕ∞} :
    a ≤ boydHeight r ↔
      ∀ v : σ → ℤ, v ≠ 0 → ∑ i, v i * r i = 0 → a ≤ (intVecSupNorm v : ℕ∞) := by
  rw [boydHeight, le_sInf_iff]
  refine ⟨fun h v hv hdot ↦ h (intVecSupNorm v : ℕ∞) ⟨v, hv, hdot, rfl⟩, ?_⟩
  rintro h _ ⟨v, hv, hdot, rfl⟩; exact h v hv hdot

/-- Characterization of `(N : ℕ∞) ≤ boydHeight r` in terms of short lattice relations. -/
theorem le_boydHeight_iff {r : σ → ℤ} {N : ℕ} :
    (N : ℕ∞) ≤ boydHeight r ↔
      ∀ v : σ → ℤ, v ≠ 0 → ∑ i, v i * r i = 0 → N ≤ intVecSupNorm v := by
  simp [le_boydHeight_iff_forall]

/-- The Boyd height of every integer vector is at least `1`. -/
theorem one_le_boydHeight (r : σ → ℤ) : 1 ≤ boydHeight r := by
  exact_mod_cast le_boydHeight_iff.mpr fun _ hv _ ↦ one_le_intVecSupNorm_of_ne_zero hv

/-- Nonzero integer vectors of norm strictly below `boydHeight r` are not orthogonal to `r`. -/
theorem dot_ne_zero_of_lt_boydHeight {r v : σ → ℤ} (hv : v ≠ 0)
    (hlt : (intVecSupNorm v : ℕ∞) < boydHeight r) : ∑ i, v i * r i ≠ 0 :=
  fun hdot ↦ hlt.not_ge (boydHeight_le_of_dot_eq_zero hv hdot)

private lemma boydHeight_le_reindex {τ : Type*} [Fintype τ] (e : σ ≃ τ) (r : τ → ℤ) :
    boydHeight r ≤ boydHeight (r ∘ e) := by
  refine le_boydHeight_iff_forall.mpr fun v hv hdot ↦ ?_
  let w : τ → ℤ := v ∘ e.symm
  have hw : w ≠ 0 := fun h ↦ hv (funext fun i ↦ by simpa [w] using congr_fun h (e i))
  have hwdot : ∑ j, w j * r j = 0 := by rw [← e.sum_comp]; simpa [w] using hdot
  exact (boydHeight_le_of_dot_eq_zero hw hwdot).trans
    (Nat.cast_le.mpr (intVecSupNorm_le_iff.mpr fun j ↦ natAbs_le_intVecSupNorm v (e.symm j)))

/-- Invariance of `boydHeight` under bijective reindexing of coordinates. -/
theorem boydHeight_reindex {τ : Type*} [Fintype τ] (e : σ ≃ τ) (r : τ → ℤ) :
    boydHeight (r ∘ e) = boydHeight r :=
  le_antisymm (by simpa [Function.comp_def] using boydHeight_le_reindex e.symm (r ∘ e))
    (boydHeight_le_reindex e r)

private lemma boydHeight_le_mul_sign (r s : σ → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    boydHeight r ≤ boydHeight (fun i ↦ s i * r i) := by
  refine le_boydHeight_iff_forall.mpr fun v hv hdot ↦ ?_
  let w : σ → ℤ := fun i ↦ s i * v i
  have hsq (i : σ) : s i * s i = 1 := by rcases hs i with h | h <;> simp [h]
  have hw : w ≠ 0 := fun h ↦ hv (funext fun i ↦ by
    simpa [w, ← mul_assoc, hsq i] using congr_arg (s i * ·) (congr_fun h i))
  have hwdot : ∑ i, w i * r i = 0 := by simpa only [w, mul_assoc, mul_left_comm (s _)] using hdot
  have hwnorm : intVecSupNorm w ≤ intVecSupNorm v := intVecSupNorm_le_iff.mpr fun i ↦ by
    have habs : (s i).natAbs = 1 := by rcases hs i with h | h <;> simp [h]
    simpa [w, Int.natAbs_mul, habs] using natAbs_le_intVecSupNorm v i
  exact (boydHeight_le_of_dot_eq_zero hw hwdot).trans (Nat.cast_le.mpr hwnorm)

/-- Invariance of `boydHeight` under replacing each entry by its absolute value. -/
@[simp] theorem boydHeight_abs (r : σ → ℤ) : boydHeight (fun i ↦ |r i|) = boydHeight r := by
  let s : σ → ℤ := fun i ↦ if 0 ≤ r i then 1 else -1
  have hs (i : σ) : s i = 1 ∨ s i = -1 := by dsimp [s]; split_ifs <;> simp
  have hsr : (fun i ↦ s i * r i) = fun i ↦ |r i| := by
    ext i; dsimp [s]; split_ifs with h <;> [simp [abs_of_nonneg h]; simp [abs_of_neg (not_le.mp h)]]
  have hsabs : (fun i ↦ s i * |r i|) = r := by
    ext i; dsimp [s]; split_ifs with h <;> [simp [abs_of_nonneg h]; simp [abs_of_neg (not_le.mp h)]]
  refine le_antisymm ?_ (hsr ▸ boydHeight_le_mul_sign r s hs)
  simpa [hsabs] using boydHeight_le_mul_sign (fun i ↦ |r i|) s hs

/-- If `r` has a zero coordinate `r i = 0`, then `boydHeight r = 1`. -/
theorem boydHeight_eq_one_of_eq_zero {r : σ → ℤ} {i : σ} (hi : r i = 0) : boydHeight r = 1 := by
  classical
  refine le_antisymm ?_ (one_le_boydHeight r)
  let v : σ → ℤ := Pi.single i 1
  have hv : v ≠ 0 := fun h ↦ by simpa [v] using congr_fun h i
  have hdot : ∑ j, v j * r j = 0 := by
    rw [Fintype.sum_eq_single i fun j hj ↦ by simp [v, hj]]; simp [v, hi]
  have hnorm : intVecSupNorm v ≤ 1 := intVecSupNorm_le_iff.mpr fun j ↦ by
    by_cases hj : j = i <;> simp [v, hj]
  exact (boydHeight_le_of_dot_eq_zero hv hdot).trans (by exact_mod_cast hnorm)

/-- When `σ` has at least two elements, `boydHeight r` is finite for every `r : σ → ℤ`. -/
theorem boydHeight_lt_top {r : σ → ℤ} (hσ : 2 ≤ Fintype.card σ) : boydHeight r < ⊤ := by
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card σ)
  by_cases hri : r i = 0
  · rw [boydHeight_eq_one_of_eq_zero hri]; exact ENat.natCast_lt_top 1
  · classical
    let v : σ → ℤ := Pi.single i (r j) - Pi.single j (r i)
    have hv : v ≠ 0 := fun h ↦ hri (by simpa [v, hij.symm] using congr_fun h j)
    have hdot : ∑ k, v k * r k = 0 := by
      simp only [v, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [Fintype.sum_eq_single i fun k hk ↦ by simp [hk],
        Fintype.sum_eq_single j fun k hk ↦ by simp [hk]]
      simp [mul_comm]
    exact (boydHeight_le_of_dot_eq_zero hv hdot).trans_lt (ENat.natCast_lt_top _)

end BoydHeight

/-! ### Geometric base-$b$ witnesses for large Boyd height -/

section GeomIntVec

/-- Geometric power vector $(1, b, b^2, \dots, b^{n-1}) \in \mathbb{Z}^{\mathrm{Fin}\, n}$. -/
def geomIntVec (n b : ℕ) : Fin n → ℤ := fun i ↦ (b : ℤ) ^ (i : ℕ)

theorem geomIntVec_def (n b : ℕ) : geomIntVec n b = fun i : Fin n ↦ (b : ℤ) ^ (i : ℕ) := rfl

@[simp, grind =] theorem geomIntVec_apply (n b : ℕ) (i : Fin n) :
    geomIntVec n b i = (b : ℤ) ^ (i : ℕ) := rfl

/-- For `1 ≤ b`, every entry of `geomIntVec n b` is strictly positive. -/
theorem geomIntVec_pos {n b : ℕ} (hb : 1 ≤ b) (i : Fin n) : 0 < geomIntVec n b i := by
  rw [geomIntVec_apply]; positivity

private lemma eq_zero_of_natAbs_lt_of_sum_geomIntVec_eq_zero :
    ∀ {n b : ℕ}, 1 ≤ b → ∀ {v : Fin n → ℤ},
      (∀ i, (v i).natAbs < b) → ∑ i, v i * geomIntVec n b i = 0 → v = 0
  | 0, _, _, _, _, _ => funext fun i ↦ i.elim0
  | n + 1, b, hb, v, hv, hsum => by
    rw [Fin.sum_univ_succ] at hsum
    have htail : ∑ j : Fin n, v j.succ * geomIntVec (n + 1) b j.succ =
        (b : ℤ) * ∑ j : Fin n, v j.succ * geomIntVec n b j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [geomIntVec_apply, Fin.val_succ, pow_succ']; ring
    rw [geomIntVec_apply, Fin.val_zero, pow_zero, mul_one, htail] at hsum
    have hdvd : (b : ℤ) ∣ v 0 := ⟨-(∑ j : Fin n, v j.succ * geomIntVec n b j), by linarith⟩
    have hv0 : v 0 = 0 :=
      Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.mp hdvd) (hv 0))
    rw [hv0, zero_add] at hsum
    have hsum' : ∑ j : Fin n, v j.succ * geomIntVec n b j = 0 :=
      (mul_eq_zero.mp hsum).resolve_left (by positivity)
    have hv' := eq_zero_of_natAbs_lt_of_sum_geomIntVec_eq_zero hb (fun j ↦ hv j.succ) hsum'
    ext i; exact Fin.cases hv0 (fun j ↦ congr_fun hv' j) i

/-- Lower bound `b ≤ boydHeight (geomIntVec n b)` for all `n : ℕ` and `1 ≤ b`. -/
theorem le_boydHeight_geomIntVec {n b : ℕ} (hb : 1 ≤ b) :
    (b : ℕ∞) ≤ boydHeight (geomIntVec n b) :=
  le_boydHeight_iff.mpr fun v hv hdot ↦ by
    by_contra hlt
    exact hv (eq_zero_of_natAbs_lt_of_sum_geomIntVec_eq_zero hb
      (fun i ↦ (natAbs_le_intVecSupNorm v i).trans_lt (not_le.mp hlt)) hdot)

/-- Exact Boyd height `boydHeight (geomIntVec n b) = b` for `2 ≤ n` and `1 ≤ b`. -/
theorem boydHeight_geomIntVec_eq {n b : ℕ} (hn : 2 ≤ n) (hb : 1 ≤ b) :
    boydHeight (geomIntVec n b) = (b : ℕ∞) := by
  refine le_antisymm ?_ (le_boydHeight_geomIntVec hb); classical
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1]
  let v : Fin n → ℤ := Pi.single i0 (b : ℤ) - Pi.single i1 1
  have hv : v ≠ 0 := fun h ↦ by simpa [v, hi01.symm] using congr_fun h i1
  have hdot : ∑ i, v i * geomIntVec n b i = 0 := by
    simp only [v, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [Fintype.sum_eq_single i0 fun i hi ↦ by simp [hi],
      Fintype.sum_eq_single i1 fun i hi ↦ by simp [hi]]; simp [i0, i1]
  have hnorm : intVecSupNorm v ≤ b := intVecSupNorm_le_iff.mpr fun i ↦ by
    by_cases h0 : i = i0; · subst h0; simp [v, hi01]
    by_cases h1 : i = i1; · subst h1; simpa [v, hi01.symm] using hb
    simp [v, h0, h1]
  exact (boydHeight_le_of_dot_eq_zero hv hdot).trans (Nat.cast_le.mpr hnorm)

/-- For every finite index type `σ` and `N : ℕ`, there exists a coordinatewise positive `r : σ → ℕ`
whose integer cast has Boyd height at least `N`. -/
theorem exists_pos_le_boydHeight {σ : Type*} [Fintype σ] (N : ℕ) :
    ∃ r : σ → ℕ, (∀ i, 0 < r i) ∧ (N : ℕ∞) ≤ boydHeight (fun i ↦ (r i : ℤ)) := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ; let b : ℕ := max N 1
  refine ⟨fun i ↦ b ^ (e i : ℕ), fun _ ↦ Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)), ?_⟩
  have hcast : (fun i : σ ↦ ((b ^ (e i : ℕ) : ℕ) : ℤ)) = geomIntVec (Fintype.card σ) b ∘ e :=
    funext fun i ↦ by simp [geomIntVec]
  rw [hcast, boydHeight_reindex]
  exact (Nat.cast_le.mpr (le_max_left N 1)).trans (le_boydHeight_geomIntVec (le_max_right N 1))

end GeomIntVec

/-! ### Directed Boyd-height filters -/

section BoydHeightFilter
variable (σ : Type*) [Fintype σ]

/-- Filter on `σ → ℤ` generated by `{r | (N : ℕ∞) ≤ boydHeight r}` for `N : ℕ`. -/
def boydHeightFilter : Filter (σ → ℤ) :=
  ⨅ N : ℕ, Filter.principal {r : σ → ℤ | (N : ℕ∞) ≤ boydHeight r}

theorem boydHeightFilter_def :
    boydHeightFilter σ = ⨅ N : ℕ, Filter.principal {r : σ → ℤ | (N : ℕ∞) ≤ boydHeight r} := rfl

/-- Filter on `σ → ℤ` of coordinatewise positive vectors with unbounded `boydHeight`. -/
def boydHeightPosFilter : Filter (σ → ℤ) :=
  ⨅ N : ℕ, Filter.principal {r : σ → ℤ | (∀ i, 0 < r i) ∧ (N : ℕ∞) ≤ boydHeight r}

theorem boydHeightPosFilter_def :
    boydHeightPosFilter σ =
      ⨅ N : ℕ, Filter.principal {r : σ → ℤ | (∀ i, 0 < r i) ∧ (N : ℕ∞) ≤ boydHeight r} := rfl

/-- Filter on `σ → ℕ` of coordinatewise positive vectors with unbounded `boydHeight`. -/
def boydHeightNatPosFilter : Filter (σ → ℕ) :=
  ⨅ N : ℕ, Filter.principal {r : σ → ℕ | (∀ i, 0 < r i) ∧
    (N : ℕ∞) ≤ boydHeight (fun i ↦ (r i : ℤ))}

theorem boydHeightNatPosFilter_def :
    boydHeightNatPosFilter σ =
      ⨅ N : ℕ, Filter.principal {r : σ → ℕ | (∀ i, 0 < r i) ∧
        (N : ℕ∞) ≤ boydHeight (fun i ↦ (r i : ℤ))} := rfl

/-- Antitone countable basis of `boydHeightFilter σ`. -/
theorem hasAntitoneBasis_boydHeightFilter :
    (boydHeightFilter σ).HasAntitoneBasis fun N : ℕ ↦ {r : σ → ℤ | (N : ℕ∞) ≤ boydHeight r} :=
  Filter.HasAntitoneBasis.iInf_principal fun M _ hMN r hr ↦ by
    change (M : ℕ∞) ≤ boydHeight r; exact (Nat.cast_le.mpr hMN).trans hr

/-- Antitone countable basis of `boydHeightPosFilter σ`. -/
theorem hasAntitoneBasis_boydHeightPosFilter :
    (boydHeightPosFilter σ).HasAntitoneBasis
      fun N : ℕ ↦ {r : σ → ℤ | (∀ i, 0 < r i) ∧ (N : ℕ∞) ≤ boydHeight r} :=
  Filter.HasAntitoneBasis.iInf_principal fun _ _ hMN _ hr ↦ ⟨hr.1, (Nat.cast_le.mpr hMN).trans hr.2⟩

/-- Antitone countable basis of `boydHeightNatPosFilter σ`. -/
theorem hasAntitoneBasis_boydHeightNatPosFilter :
    (boydHeightNatPosFilter σ).HasAntitoneBasis
      fun N : ℕ ↦ {r : σ → ℕ | (∀ i, 0 < r i) ∧ (N : ℕ∞) ≤ boydHeight (fun i ↦ (r i : ℤ))} :=
  Filter.HasAntitoneBasis.iInf_principal fun _ _ hMN _ hr ↦ ⟨hr.1, (Nat.cast_le.mpr hMN).trans hr.2⟩

/-- The positive Boyd-height filter refines `boydHeightFilter σ`. -/
theorem boydHeightPosFilter_le_boydHeightFilter : boydHeightPosFilter σ ≤ boydHeightFilter σ :=
  iInf_mono fun _ ↦ Filter.principal_mono.mpr fun _ hr ↦ hr.2

/-- `boydHeightNatPosFilter σ` is non-trivial for every finite index type `σ`. -/
instance instNeBotBoydHeightNatPosFilter : (boydHeightNatPosFilter σ).NeBot :=
  (hasAntitoneBasis_boydHeightNatPosFilter σ).toHasBasis.neBot_iff.mpr
    fun {N} _ ↦ exists_pos_le_boydHeight N

/-- `boydHeightPosFilter σ` is non-trivial for every finite index type `σ`. -/
instance instNeBotBoydHeightPosFilter : (boydHeightPosFilter σ).NeBot :=
  (hasAntitoneBasis_boydHeightPosFilter σ).toHasBasis.neBot_iff.mpr fun {N} _ ↦ by
    obtain ⟨r, hpos, hr⟩ := exists_pos_le_boydHeight (σ := σ) N
    exact ⟨fun i ↦ (r i : ℤ), ⟨fun i ↦ Int.natCast_pos.mpr (hpos i), hr⟩⟩

/-- `boydHeightFilter σ` is non-trivial for every finite index type `σ`. -/
instance instNeBotBoydHeightFilter : (boydHeightFilter σ).NeBot :=
  Filter.NeBot.mono (instNeBotBoydHeightPosFilter σ) (boydHeightPosFilter_le_boydHeightFilter σ)

variable {σ}

/-- Coordinatewise integer casting sends `boydHeightNatPosFilter σ` to `boydHeightPosFilter σ`. -/
theorem tendsto_intCast_boydHeightPosFilter :
    Filter.Tendsto (fun (r : σ → ℕ) (i : σ) ↦ (r i : ℤ))
      (boydHeightNatPosFilter σ) (boydHeightPosFilter σ) :=
  ((hasAntitoneBasis_boydHeightNatPosFilter σ).toHasBasis.tendsto_iff
    (hasAntitoneBasis_boydHeightPosFilter σ).toHasBasis).mpr fun N _ ↦
    ⟨N, trivial, fun _ hr ↦ ⟨fun i ↦ Int.natCast_pos.mpr (hr.1 i), hr.2⟩⟩

/-- Coordinatewise casting sends `boydHeightNatPosFilter σ` into `boydHeightFilter σ`. -/
theorem tendsto_intCast_boydHeightFilter :
    Filter.Tendsto (fun (r : σ → ℕ) (i : σ) ↦ (r i : ℤ))
      (boydHeightNatPosFilter σ) (boydHeightFilter σ) :=
  tendsto_intCast_boydHeightPosFilter.mono_right (boydHeightPosFilter_le_boydHeightFilter σ)

/-- Metric characterization of convergence along `boydHeightFilter σ`. -/
theorem tendsto_boydHeightFilter_iff {α : Type*} [PseudoMetricSpace α]
    {u : (σ → ℤ) → α} {a : α} :
    Filter.Tendsto u (boydHeightFilter σ) (𝓝 a) ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ r : σ → ℤ, (N : ℕ∞) ≤ boydHeight r → dist (u r) a < ε := by
  simpa only [true_and, Set.mem_ofPred_eq, Metric.mem_ball] using
    (hasAntitoneBasis_boydHeightFilter σ).toHasBasis.tendsto_iff Metric.nhds_basis_ball

/-- Metric characterization of convergence along `boydHeightPosFilter σ`. -/
theorem tendsto_boydHeightPosFilter_iff {α : Type*} [PseudoMetricSpace α]
    {u : (σ → ℤ) → α} {a : α} :
    Filter.Tendsto u (boydHeightPosFilter σ) (𝓝 a) ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ r : σ → ℤ,
        (∀ i, 0 < r i) → (N : ℕ∞) ≤ boydHeight r → dist (u r) a < ε := by
  simpa only [true_and, Set.mem_ofPred_eq, Metric.mem_ball, and_imp] using
    (hasAntitoneBasis_boydHeightPosFilter σ).toHasBasis.tendsto_iff Metric.nhds_basis_ball

/-- Metric characterization of convergence along `boydHeightNatPosFilter σ`. -/
theorem tendsto_boydHeightNatPosFilter_iff {α : Type*} [PseudoMetricSpace α]
    {u : (σ → ℕ) → α} {a : α} :
    Filter.Tendsto u (boydHeightNatPosFilter σ) (𝓝 a) ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ r : σ → ℕ,
        (∀ i, 0 < r i) → (N : ℕ∞) ≤ boydHeight (fun i ↦ (r i : ℤ)) → dist (u r) a < ε := by
  simpa only [true_and, Set.mem_ofPred_eq, Metric.mem_ball, and_imp] using
    (hasAntitoneBasis_boydHeightNatPosFilter σ).toHasBasis.tendsto_iff Metric.nhds_basis_ball

end BoydHeightFilter

/-! ### Boyd's continuous torus equidistribution theorem -/

section Equidistribution

/-- Continuous monomial curve $\gamma_r \colon \mathbb{T} \to \mathbb{T}^\sigma$ sending
$\theta \in \mathbb{R}/\mathbb{Z}$ to $(r_i \theta)_{i \in \sigma}$. -/
def unitAddCircleCurve {σ : Type*} (r : σ → ℤ) : C(UnitAddCircle, UnitAddTorus σ) :=
  ⟨fun θ i ↦ r i • θ, by fun_prop⟩

theorem unitAddCircleCurve_def {σ : Type*} (r : σ → ℤ) :
    unitAddCircleCurve r = ⟨fun θ i ↦ r i • θ, by fun_prop⟩ := rfl

@[simp, grind =] theorem unitAddCircleCurve_apply {σ : Type*} (r : σ → ℤ) (θ : UnitAddCircle)
    (i : σ) : unitAddCircleCurve r θ i = r i • θ := rfl

section FiniteTorus
variable {σ : Type*} [Fintype σ]

private lemma prod_fourier_eq_fourier_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (θ : UnitAddCircle) :
    ∏ i ∈ s, AddCircle.fourier (f i) θ = AddCircle.fourier (∑ i ∈ s, f i) θ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.prod_cons, Finset.sum_cons, AddCircle.fourier_add, ih]

/-- Pulling back `UnitAddTorus.mFourier m` along `unitAddCircleCurve r` gives
`AddCircle.fourier (∑ i, m i * r i)`. -/
theorem mFourier_unitAddCircleCurve_apply (m r : σ → ℤ) (θ : UnitAddCircle) :
    mFourier m (unitAddCircleCurve r θ) = AddCircle.fourier (∑ i, m i * r i) θ := by
  rw [mFourier, ContinuousMap.coe_mk, ← prod_fourier_eq_fourier_sum]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [AddCircle.fourier_apply, mul_smul]

private lemma integral_fourier_unitAddCircle_eq_zero {k : ℤ} (hk : k ≠ 0) :
    ∫ θ : UnitAddCircle, AddCircle.fourier k θ = 0 :=
  integral_eq_zero_of_add_right_eq_neg (AddCircle.fourier_add_half_inv_index hk zero_lt_one)

/-- Character vanishing along `unitAddCircleCurve r`: every nonzero Fourier character of supremum
norm strictly below `boydHeight r` has zero integral over `UnitAddCircle`. -/
theorem integral_mFourier_unitAddCircleCurve_eq_zero {m r : σ → ℤ} (hm : m ≠ 0)
    (hlt : (intVecSupNorm m : ℕ∞) < boydHeight r) :
    ∫ θ : UnitAddCircle, mFourier m (unitAddCircleCurve r θ) = 0 := by
  simp_rw [mFourier_unitAddCircleCurve_apply]
  exact integral_fourier_unitAddCircle_eq_zero (dot_ne_zero_of_lt_boydHeight hm hlt)

private lemma integral_mFourier_eq_ite (m : σ → ℤ) :
    ∫ θ : UnitAddTorus σ, mFourier m θ = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm; simp [mFourier_zero]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
    rw [mFourier, ContinuousMap.coe_mk, MeasureTheory.integral_fintype_prod_volume_eq_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (integral_fourier_unitAddCircle_eq_zero hi)

private lemma tendsto_integral_mFourier_unitAddCircle (m : σ → ℤ) :
    Filter.Tendsto (fun r : σ → ℤ ↦ ∫ θ : UnitAddCircle, mFourier m (unitAddCircleCurve r θ))
      (boydHeightFilter σ) (𝓝 (∫ θ : UnitAddTorus σ, mFourier m θ)) := by
  rw [tendsto_boydHeightFilter_iff]; intro ε hε
  refine ⟨intVecSupNorm m + 1, fun r hr ↦ ?_⟩
  by_cases hm : m = 0
  · subst hm; simp [mFourier_zero, hε]
  · have hlt : (intVecSupNorm m : ℕ∞) < boydHeight r :=
      (Nat.cast_lt.mpr (Nat.lt_succ_self _)).trans_le hr
    rw [integral_mFourier_unitAddCircleCurve_eq_zero hm hlt, integral_mFourier_eq_ite]
    simpa [hm] using hε

private lemma dist_integral_prob_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (f g : C(X, ℂ)) :
    dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm,
    ← integral_sub (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const ‖f - g‖)
    (Filter.Eventually.of_forall fun x ↦ (f - g).norm_coe_le_norm x)).trans_eq (by simp))

/-- **Boyd's continuous torus equidistribution theorem** (complex-valued form): for every continuous
observable `f : C(UnitAddTorus σ, ℂ)`, the circle integrals
`∫ θ : UnitAddCircle, f (unitAddCircleCurve r θ)` converge to `∫ θ : UnitAddTorus σ, f θ` along
`boydHeightFilter σ`. -/
theorem tendsto_integral_unitAddCircle_of_continuous (f : C(UnitAddTorus σ, ℂ)) :
    Filter.Tendsto (fun r : σ → ℤ ↦ ∫ θ : UnitAddCircle, f (unitAddCircleCurve r θ))
      (boydHeightFilter σ) (𝓝 (∫ θ : UnitAddTorus σ, f θ)) := by
  have hspan : ∀ g ∈ Submodule.span ℂ (Set.range (mFourier (d := σ))),
      Filter.Tendsto (fun r : σ → ℤ ↦ ∫ θ : UnitAddCircle, g (unitAddCircleCurve r θ))
        (boydHeightFilter σ) (𝓝 (∫ θ : UnitAddTorus σ, g θ)) := fun g hg ↦ by
    refine Submodule.span_induction ?_ (by simp) ?_ ?_ hg
    · rintro _ ⟨m, rfl⟩; exact tendsto_integral_mFourier_unitAddCircle m
    · intro p q _ _ hp hq
      simp only [add_apply]
      have ht (h : C(UnitAddTorus σ, ℂ)) : Integrable (fun θ ↦ h θ) volume :=
        h.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hc (h : C(UnitAddTorus σ, ℂ)) (r : σ → ℤ) :
          Integrable (fun θ : UnitAddCircle ↦ h (unitAddCircleCurve r θ)) volume :=
        (h.continuous.comp (unitAddCircleCurve r).continuous).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      simp_rw [fun r ↦ integral_add (hc p r) (hc q r), integral_add (ht p) (ht q)]
      exact hp.add hq
    · intro c p _ hp
      simp only [FunLike.coe_smul, Pi.smul_apply, integral_smul]; exact hp.const_smul c
  rw [tendsto_boydHeightFilter_iff]; intro ε hε
  have hmem : f ∈ closure (Submodule.span ℂ (Set.range (mFourier (d := σ))) :
      Set C(UnitAddTorus σ, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, span_mFourier_closure_eq_top]; trivial
  obtain ⟨g, hg_mem, hfg⟩ := Metric.mem_closure_iff.mp hmem (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := tendsto_boydHeightFilter_iff.mp (hspan g hg_mem) (ε / 3) (by positivity)
  refine ⟨N, fun r hr ↦ ?_⟩
  have h1 : dist (∫ θ : UnitAddCircle, f (unitAddCircleCurve r θ))
      (∫ θ : UnitAddCircle, g (unitAddCircleCurve r θ)) ≤ dist f g := by
    refine (dist_integral_prob_le volume (f.comp (unitAddCircleCurve r))
      (g.comp (unitAddCircleCurve r))).trans ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun θ ↦
      (f - g).norm_coe_le_norm (unitAddCircleCurve r θ)
  have h2 := hN r hr
  have h3 : dist (∫ θ : UnitAddTorus σ, g θ) (∫ θ : UnitAddTorus σ, f θ) ≤ dist f g :=
    (dist_integral_prob_le volume g f).trans_eq (dist_comm g f)
  exact (dist_triangle4 _ _ _ _).trans_lt (by linarith)

private lemma re_integral_ofReal_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (g : C(X, ℝ)) :
    (∫ x, (g x : ℂ) ∂μ).re = ∫ x, g x ∂μ := by
  have hint : Integrable (fun x ↦ (g x : ℂ)) μ :=
    (Complex.continuous_ofReal.comp g.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simpa only [Complex.reCLM_apply, Complex.ofReal_re] using
    (Complex.reCLM.integral_comp_comm hint).symm

/-- **Boyd's continuous torus equidistribution theorem** (real-valued form): for every continuous
observable `f : C(UnitAddTorus σ, ℝ)`, the circle integrals
`∫ θ : UnitAddCircle, f (unitAddCircleCurve r θ)` converge to `∫ θ : UnitAddTorus σ, f θ` along
`boydHeightFilter σ`. -/
theorem tendsto_integral_unitAddCircle_of_continuous_real (f : C(UnitAddTorus σ, ℝ)) :
    Filter.Tendsto (fun r : σ → ℤ ↦ ∫ θ : UnitAddCircle, f (unitAddCircleCurve r θ))
      (boydHeightFilter σ) (𝓝 (∫ θ : UnitAddTorus σ, f θ)) := by
  let fℂ : C(UnitAddTorus σ, ℂ) := ⟨fun θ ↦ (f θ : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_integral_unitAddCircle_of_continuous fℂ)
  have hc (r : σ → ℤ) : (∫ θ : UnitAddCircle, fℂ (unitAddCircleCurve r θ)).re =
      ∫ θ : UnitAddCircle, f (unitAddCircleCurve r θ) :=
    re_integral_ofReal_continuous volume (f.comp (unitAddCircleCurve r))
  have ht : (∫ θ : UnitAddTorus σ, fℂ θ).re = ∫ θ : UnitAddTorus σ, f θ :=
    re_integral_ofReal_continuous volume f
  simpa only [Function.comp_def, hc, ht] using h

end FiniteTorus
end Equidistribution

/-! ### Univariate Kronecker / power substitution -/

section KroneckerSubst

section CommSemiring
variable {σ R : Type*} [CommSemiring R]

/-- Kronecker / power substitution $X_i \mapsto X^{r_i}$ into `Polynomial R`. -/
def kroneckerSubst (r : σ → ℕ) : MvPolynomial σ R →ₐ[R] Polynomial R :=
  MvPolynomial.aeval fun i ↦ Polynomial.X ^ r i

theorem kroneckerSubst_def (r : σ → ℕ) :
    kroneckerSubst (R := R) r = MvPolynomial.aeval fun i ↦ Polynomial.X ^ r i := rfl

@[grind =] theorem kroneckerSubst_C (r : σ → ℕ) (a : R) :
    kroneckerSubst r (C a) = Polynomial.C a := by simp [kroneckerSubst]

@[simp, grind =] theorem kroneckerSubst_X (r : σ → ℕ) (i : σ) :
    kroneckerSubst r (X i : MvPolynomial σ R) = Polynomial.X ^ r i := by simp [kroneckerSubst]

/-- `kroneckerSubst r` sends `monomial α a` to `Polynomial.monomial (α.sum fun i k ↦ k * r i) a`. -/
@[simp, grind =] theorem kroneckerSubst_monomial (r : σ → ℕ) (α : σ →₀ ℕ) (a : R) :
    kroneckerSubst r (monomial α a) = Polynomial.monomial (α.sum fun i k ↦ k * r i) a := by
  rw [kroneckerSubst, aeval_monomial, Polynomial.algebraMap_eq,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  congr 1; rw [Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm]

end CommSemiring

/-- Compatibility of `kroneckerSubst` with torus evaluation along `unitAddCircleCurve`. -/
theorem eval_fourier_kroneckerSubst {σ : Type*} (r : σ → ℕ) (P : MvPolynomial σ ℂ)
    (θ : UnitAddCircle) :
    (kroneckerSubst r P).eval (AddCircle.fourier 1 θ) =
      toUnitAddTorus σ P (unitAddCircleCurve (fun i ↦ (r i : ℤ)) θ) := by
  rw [toUnitAddTorus_apply]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => rw [map_add, Polynomial.eval_add, map_add, hP, hQ]
  | mul_X P i hP =>
    rw [map_mul, Polynomial.eval_mul, map_mul, hP, kroneckerSubst_X, Polynomial.eval_pow,
      Polynomial.eval_X, eval_X, unitAddCircleCurve_apply]
    congr 1; simp [AddCircle.fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul]

section FiniteSupport
variable {σ R : Type*} [Fintype σ] [CommSemiring R]

/-- On a finite variable set `σ`, `kroneckerSubst r (monomial α a)` equals
`Polynomial.monomial (∑ i, α i * r i) a`. -/
theorem kroneckerSubst_monomial_eq_sum (r : σ → ℕ) (α : σ →₀ ℕ) (a : R) :
    kroneckerSubst r (monomial α a) = Polynomial.monomial (∑ i, α i * r i) a := by
  rw [kroneckerSubst_monomial, Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _]

/-- Twice the maximum coordinate exponent appearing in the support of `P : MvPolynomial σ R`. -/
def expDiameter (P : MvPolynomial σ R) : ℕ :=
  2 * P.support.sup fun α ↦ Finset.univ.sup fun i ↦ α i

theorem expDiameter_def (P : MvPolynomial σ R) :
    expDiameter P = 2 * P.support.sup fun α ↦ Finset.univ.sup fun i ↦ α i := rfl

@[simp, grind =] theorem expDiameter_zero : expDiameter (0 : MvPolynomial σ R) = 0 := by
  simp [expDiameter]

@[simp, grind =] theorem expDiameter_C (a : R) : expDiameter (C a : MvPolynomial σ R) = 0 := by
  classical by_cases ha : a = 0 <;> simp [expDiameter, support_C, ha]

private lemma apply_le_expDiameter_of_mem_support {P : MvPolynomial σ R} {α : σ →₀ ℕ}
    (hα : α ∈ P.support) (i : σ) : α i ≤ expDiameter P := by
  have h1 : α i ≤ Finset.univ.sup fun j ↦ α j :=
    Finset.le_sup (f := fun j ↦ α j) (Finset.mem_univ i)
  have h2 := h1.trans (Finset.le_sup (f := fun β : σ →₀ ℕ ↦ Finset.univ.sup fun j ↦ β j) hα)
  rw [expDiameter]; omega

/-- When `boydHeight (fun i ↦ (r i : ℤ))` is at least `expDiameter P + 1`, the exponent dot-product
map `α ↦ ∑ i, α i * r i` is injective on `P.support`. -/
theorem injOn_support_dot_of_boydHeight {P : MvPolynomial σ R} {r : σ → ℕ}
    (hr : ((expDiameter P + 1 : ℕ) : ℕ∞) ≤ boydHeight (fun i ↦ (r i : ℤ))) :
    Set.InjOn (fun α : σ →₀ ℕ ↦ ∑ i : σ, α i * r i) P.support := by
  intro α hα β hβ hdot_nat; by_contra hne
  let v : σ → ℤ := fun i ↦ (α i : ℤ) - (β i : ℤ)
  have hv : v ≠ 0 := fun hv0 ↦ hne (Finsupp.ext fun i ↦ by
    have hi : (α i : ℤ) - (β i : ℤ) = 0 := congr_fun hv0 i; omega)
  have hdot : ∑ i : σ, v i * (r i : ℤ) = 0 := by
    simp only [v, sub_mul, Finset.sum_sub_distrib]
    simpa only [Nat.cast_sum, Nat.cast_mul] using
      sub_eq_zero.mpr (congr_arg (Nat.cast (R := ℤ)) hdot_nat)
  have hge : expDiameter P + 1 ≤ intVecSupNorm v := le_boydHeight_iff.mp hr v hv hdot
  have hle : intVecSupNorm v ≤ expDiameter P := intVecSupNorm_le_iff.mpr fun i ↦ by
    have hαi := apply_le_expDiameter_of_mem_support hα i
    have hβi := apply_le_expDiameter_of_mem_support hβ i
    dsimp [v]; omega
  omega

private lemma coeff_kroneckerSubst_eq_sum (P : MvPolynomial σ R) (r : σ → ℕ) (n : ℕ) :
    (kroneckerSubst r P).coeff n =
      ∑ α ∈ P.support, if (∑ i : σ, α i * r i) = n then P.coeff α else 0 := by
  conv_lhs => rw [P.as_sum]
  simp_rw [map_sum, kroneckerSubst_monomial_eq_sum, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, Finsupp.single_apply, eq_comm (a := n)]

/-- Under the Boyd-height separation bound, the `(∑ i, α i * r i)`-th coefficient of
`kroneckerSubst r P` equals `P.coeff α` for every `α ∈ P.support`. -/
theorem coeff_kroneckerSubst_of_mem_support {P : MvPolynomial σ R} {r : σ → ℕ}
    (hr : ((expDiameter P + 1 : ℕ) : ℕ∞) ≤ boydHeight (fun i ↦ (r i : ℤ)))
    {α : σ →₀ ℕ} (hα : α ∈ P.support) :
    (kroneckerSubst r P).coeff (∑ i : σ, α i * r i) = P.coeff α := by
  have hinj := injOn_support_dot_of_boydHeight hr
  rw [coeff_kroneckerSubst_eq_sum, Finset.sum_eq_single α
    (fun β hβ hβα ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hinj hβ hα h) hβα)
    (fun habs ↦ absurd hα habs)]
  simp

private lemma support_kroneckerSubst_eq_image {P : MvPolynomial σ R} {r : σ → ℕ}
    (hr : ((expDiameter P + 1 : ℕ) : ℕ∞) ≤ boydHeight (fun i ↦ (r i : ℤ))) :
    (kroneckerSubst r P).support = P.support.image fun α : σ →₀ ℕ ↦ ∑ i : σ, α i * r i := by
  ext n; simp only [Polynomial.mem_support_iff, Finset.mem_image]
  refine ⟨fun hn ↦ ?_, ?_⟩
  · by_contra hno; push Not at hno; refine hn ?_
    rw [coeff_kroneckerSubst_eq_sum]
    exact Finset.sum_eq_zero fun α hα ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hno α hα)
  · rintro ⟨α, hα, rfl⟩
    rw [coeff_kroneckerSubst_of_mem_support hr hα]; exact mem_support_iff.mp hα

/-- When `boydHeight (fun i ↦ (r i : ℤ))` is at least `expDiameter P + 1`, `kroneckerSubst r P` has
the same number of nonzero terms as `P`. -/
theorem card_support_kroneckerSubst {P : MvPolynomial σ R} {r : σ → ℕ}
    (hr : ((expDiameter P + 1 : ℕ) : ℕ∞) ≤ boydHeight (fun i ↦ (r i : ℤ))) :
    (kroneckerSubst r P).support.card = P.support.card :=
  (support_kroneckerSubst_eq_image hr).symm ▸
    Finset.card_image_of_injOn (injOn_support_dot_of_boydHeight hr)

/-- Kronecker substitution preserves `P ≠ 0` when `expDiameter P + 1 ≤ boydHeight r`. -/
theorem kroneckerSubst_ne_zero {P : MvPolynomial σ R} {r : σ → ℕ}
    (hr : ((expDiameter P + 1 : ℕ) : ℕ∞) ≤ boydHeight (fun i ↦ (r i : ℤ))) (hP : P ≠ 0) :
    kroneckerSubst r P ≠ 0 := fun hzero ↦ hP <| by
  have hcard := card_support_kroneckerSubst hr
  simpa [hzero] using hcard.symm

end FiniteSupport

section SeminormedCoeff
variable {σ R : Type*} [Fintype σ] [SeminormedCommRing R]

/-- When `boydHeight (fun i ↦ (r i : ℤ))` is at least `expDiameter P + 1`, Kronecker substitution
preserves the `ℝ≥0`-valued supremum norm of coefficients. -/
theorem sup_nnnorm_coeff_kroneckerSubst {P : MvPolynomial σ R} {r : σ → ℕ}
    (hr : ((expDiameter P + 1 : ℕ) : ℕ∞) ≤ boydHeight (fun i ↦ (r i : ℤ))) :
    (kroneckerSubst r P).support.sup (fun n ↦ ‖(kroneckerSubst r P).coeff n‖₊) =
      P.support.sup (fun α ↦ ‖P.coeff α‖₊) := by
  rw [support_kroneckerSubst_eq_image hr, Finset.sup_image]
  exact Finset.sup_congr rfl fun α hα ↦
    congr_arg nnNorm (coeff_kroneckerSubst_of_mem_support hr hα)

end SeminormedCoeff

end KroneckerSubst
end MvPolynomial
end
