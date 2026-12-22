module

public import PaperLib.Algebra.Order.RealNullstellensatz
public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.LinearAlgebra.AffineSpace.Centroid
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Combination

/-!
# Theta-Body Hierarchy, 2-Level Polytopes, and Exactness Criteria

This module develops the theta-body semidefinite relaxation hierarchy (`TH_k(I)`) of
Gouveia–Parrilo–Thomas (2010) for real polynomial ideals `I : Ideal (MvPolynomial σ ℝ)` and
establishes the geometric characterization of first-order theta-exactness:

1. **Bounded-degree SOS modulo an ideal (`IsKSosMod`)**: `f - s ∈ I` with
   `IsBoundedDegreeSOS k s`.
2. **Theta-body hierarchy (`thetaBody`)**: `thetaBody k I`, the closed convex set of points where
   every affine `IsKSosMod k I` polynomial is nonnegative, containing
   `closure (convexHull ℝ (MvPolynomial.zeroLocus ℝ I))`.
3. **Theta-exactness & 2-level sets (`IsThetaExact`, `IsTwoLevel`)**: `thetaBody k I` matching
   the closed convex hull of `zeroLocus ℝ I`, and polytopes cut out by affine inequalities taking
   at most two values on `V`, invariant under `IsTwoLevel.of_affineEquiv`.
4. **Compressed characterization (`isThetaExact_one_iff_isTwoLevel`)**: for finite real varieties
   of real ideals (`I.IsReal`), `IsThetaExact 1 I ↔ IsTwoLevel (MvPolynomial.zeroLocus ℝ I)`.
5. **0/1 polytopes in affine subspaces (`isTwoLevel_of_eq_affineSubspace_inter_unitCube`)**:
   every 0/1 point set whose convex hull equals `L ∩ [0, 1]^σ` is 2-level (Sullivant 2006).
6. **Non-vacuity & sharpness witnesses on `Fin 1`**: `⟨X 0 ^ 2 - X 0⟩`,
   `⟨X 0 * (X 0 - 1) * (X 0 - 2)⟩`, and non-real `⟨X 0 ^ 3⟩`.

## References

* J. A. De Loera, C. Hillar, P. N. Malkin, M. Omar, *Recognizing Graph Theoretic Properties with
  Polynomial Ideals*, arXiv:1002.4435 (2010) (source licensed under CC BY 3.0).
-/

public section

open Filter MvPolynomial Set Topology
open scoped Matrix

namespace Optimization.SumOfSquares

section PrivateHelpers

private lemma totalDegree_neg_le {σ : Type*} (p : MvPolynomial σ ℝ) :
    (-p).totalDegree ≤ p.totalDegree := (neg_one_smul ℝ p) ▸ totalDegree_smul_le (-1) p

private lemma totalDegree_sub_le' {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree :=
  (sub_eq_add_neg p q).symm ▸
    (totalDegree_add p (-q)).trans (max_le_max_left _ (totalDegree_neg_le q))

private lemma eq_zero_of_degree_eq_zero {σ : Type*} {d : σ →₀ ℕ}
    (hd : (d.sum fun _ e ↦ e) = 0) : d = 0 := by
  ext s; by_contra hs
  have hle := Finset.single_le_sum (f := (d : σ → ℕ)) (fun _ _ ↦ Nat.zero_le _)
    (Finsupp.mem_support_iff.mpr hs)
  change d s ≤ d.sum fun _ e ↦ e at hle; simp_all

private lemma exists_eq_single_one_of_degree_eq_one {σ : Type*} {d : σ →₀ ℕ}
    (hd : (d.sum fun _ e ↦ e) = 1) : ∃ i : σ, d = Finsupp.single i 1 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : σ, d i ≠ 0 := by
    by_contra! hall; have h0 : d = 0 := Finsupp.ext hall; rw [h0, Finsupp.sum_zero_index] at hd
    omega
  have hle : d i ≤ d.sum fun _ e ↦ e := Finset.single_le_sum (f := (d : σ → ℕ))
    (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
  refine ⟨i, Finsupp.ext fun j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; simp; omega
  · rw [Finsupp.single_eq_of_ne hji]; by_contra hj0
    have h := Finset.sum_le_sum_of_subset (f := (d : σ → ℕ)) (by
      simp [Finset.insert_subset_iff, Finsupp.mem_support_iff, hi, hj0] : {i, j} ⊆ d.support)
    rw [Finset.sum_pair (Ne.symm hji)] at h; change d i + d j ≤ d.sum fun _ e ↦ e at h; omega

private lemma eval_convexCombo_of_totalDegree_le_one {σ : Type*} {f : MvPolynomial σ ℝ}
    (hf : f.totalDegree ≤ 1) (x y : σ → ℝ) {a b : ℝ} (hab : a + b = 1) :
    eval (a • x + b • y) f = a * eval x f + b * eval y f := by
  classical
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ((MvPolynomial.le_totalDegree hd).trans hf) with
    h0 | h1
  · obtain rfl := eq_zero_of_degree_eq_zero h0
    simp only [monomial_zero', eval_C]; linear_combination (f.coeff 0) * hab.symm
  · obtain ⟨i, rfl⟩ := exists_eq_single_one_of_degree_eq_one h1
    rw [← MvPolynomial.C_mul_X_eq_monomial]
    simp only [map_mul, eval_C, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma convex_eval_nonneg {σ : Type*} {g : MvPolynomial σ ℝ} (hg : g.totalDegree ≤ 1) :
    Convex ℝ {x : σ → ℝ | 0 ≤ eval x g} := fun x hx y hy a b ha hb hab ↦ by
  change 0 ≤ eval (a • x + b • y) g; rw [eval_convexCombo_of_totalDegree_le_one hg x y hab]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

private lemma convex_dotProduct_le {d : Type*} [Fintype d] (w : d → ℝ) (c : ℝ) :
    Convex ℝ {x : d → ℝ | x ⬝ᵥ w ≤ c} := fun x hx y hy a b ha hb hab ↦ by
  change (a • x + b • y) ⬝ᵥ w ≤ c; change x ⬝ᵥ w ≤ c at hx; change y ⬝ᵥ w ≤ c at hy
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  calc a * (x ⬝ᵥ w) + b * (y ⬝ᵥ w) ≤ a * c + b * c :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = c := by rw [← add_mul, hab, one_mul]

private noncomputable def polyCoords {σ : Type*} (g : MvPolynomial σ ℝ) :
    ℝ × (σ → ℝ) := (g.coeff 0, fun i ↦ g.coeff (Finsupp.single i 1))

private noncomputable def linPoly {σ : Type*} [Fintype σ] (b : ℝ) (c : σ → ℝ) :
    MvPolynomial σ ℝ := C b + ∑ i : σ, C (c i) * X i

private lemma totalDegree_linPoly_le {σ : Type*} [Fintype σ] (b : ℝ) (c : σ → ℝ) :
    (linPoly b c).totalDegree ≤ 1 :=
  (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_finsetSum_le fun i _ ↦
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X i, zero_add])))

private lemma eval_linPoly {σ : Type*} [Fintype σ] (b : ℝ) (c x : σ → ℝ) :
    eval x (linPoly b c) = b + c ⬝ᵥ x := by simp [linPoly, dotProduct]

private lemma linPoly_add {σ : Type*} [Fintype σ] (b₁ b₂ : ℝ) (c₁ c₂ : σ → ℝ) :
    linPoly (b₁ + b₂) (c₁ + c₂) = linPoly b₁ c₁ + linPoly b₂ c₂ := by
  simp only [linPoly, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]; ring

private lemma linPoly_smul {σ : Type*} [Fintype σ] (a b : ℝ) (c : σ → ℝ) :
    linPoly (a * b) (a • c) = a • linPoly b c := by
  simp only [linPoly, Pi.smul_apply, smul_eq_mul, smul_eq_C_mul, map_mul, mul_add,
    Finset.mul_sum, mul_assoc]

private lemma eq_linPoly_of_totalDegree_le_one {σ : Type*} [Fintype σ] {g : MvPolynomial σ ℝ}
    (hg : g.totalDegree ≤ 1) : g = linPoly (polyCoords g).1 (polyCoords g).2 := by
  classical
  ext d; by_cases hd : (d.sum fun _ e ↦ e) ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h0 | h1
    · obtain rfl := eq_zero_of_degree_eq_zero h0
      simp [linPoly, polyCoords, coeff_X, eq_comm (a := (0 : σ →₀ ℕ))]
    · obtain ⟨j, rfl⟩ := exists_eq_single_one_of_degree_eq_one h1
      rw [linPoly, polyCoords, AddMonoidAlgebra.coeff_add, add_apply, coeff_C]
      split_ifs with h0
      · exact False.elim (Finsupp.single_ne_zero.mpr one_ne_zero h0)
      · rw [zero_add, coeff_sum, Finset.sum_eq_single j]
        · rw [coeff_C_mul, coeff_X]; split_ifs with h1 <;> [rw [mul_one]; exact absurd rfl h1]
        · intro i _ hij; rw [coeff_C_mul, coeff_X]; split_ifs with h1 <;>
            [exact absurd (Finsupp.single_left_injective one_ne_zero h1.symm) hij; rw [mul_zero]]
        · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  · have hdeg0 {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ 1) : p.coeff d = 0 := by
      by_contra hc; have := (MvPolynomial.le_totalDegree (mem_support_iff.mpr hc)).trans hp; omega
    rw [hdeg0 hg, hdeg0 (totalDegree_linPoly_le _ _)]

private lemma linearMap_dotProduct_single {d : Type*} [Fintype d] [DecidableEq d]
    (L : (d → ℝ) →ₗ[ℝ] ℝ) (x : d → ℝ) : (fun i ↦ L (Pi.single i 1)) ⬝ᵥ x = L x := by
  have hx : x = ∑ i : d, x i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma affineMap_apply_eq_dotProduct {d : Type*} [Fintype d] [DecidableEq d]
    (φ : (d → ℝ) →ᵃ[ℝ] ℝ) (x : d → ℝ) :
    φ x = φ 0 + (fun i ↦ φ.linear (Pi.single i 1)) ⬝ᵥ x := by
  rw [show φ x = φ 0 + φ.linear x by simpa [vadd_eq_add, add_comm] using φ.map_vadd 0 x,
    linearMap_dotProduct_single]

private noncomputable def linPolyOfAffine {σ : Type*} [Fintype σ] [DecidableEq σ]
    (φ : (σ → ℝ) →ᵃ[ℝ] ℝ) : MvPolynomial σ ℝ := linPoly (φ 0) (fun i ↦ φ.linear (Pi.single i 1))

private lemma eval_linPolyOfAffine {σ : Type*} [Fintype σ] [DecidableEq σ]
    (φ : (σ → ℝ) →ᵃ[ℝ] ℝ) (x : σ → ℝ) : eval x (linPolyOfAffine φ) = φ x := by
  rw [linPolyOfAffine, eval_linPoly, ← affineMap_apply_eq_dotProduct]

private noncomputable def affineOfPoly {σ : Type*} [Fintype σ] (g : MvPolynomial σ ℝ)
    (hg : g.totalDegree ≤ 1) : (σ → ℝ) →ᵃ[ℝ] ℝ where
  toFun := fun x ↦ eval x g
  linear := { toFun := fun v ↦ (polyCoords g).2 ⬝ᵥ v,
              map_add' := fun u v ↦ by simp [dotProduct_add],
              map_smul' := fun c u ↦ by simp [dotProduct_smul] }
  map_vadd' := fun v p ↦ by
    have hev (y : σ → ℝ) : eval y g = (polyCoords g).1 + (polyCoords g).2 ⬝ᵥ y := by
      conv_lhs => rw [eq_linPoly_of_totalDegree_le_one hg, eval_linPoly]
    simp only [vadd_eq_add, hev, dotProduct_add, LinearMap.coe_mk, AddHom.coe_mk]; ring

private lemma affineSubspace_eq_zeroSet_of_nonempty {σ : Type*} [Finite σ]
    (L : AffineSubspace ℝ (σ → ℝ)) (hL : (L : Set (σ → ℝ)).Nonempty) :
    ∃ (r : ℕ) (a : Fin r → MvPolynomial σ ℝ), (∀ i, (a i).totalDegree ≤ 1) ∧
      (L : Set (σ → ℝ)) = {x : σ → ℝ | ∀ i, eval x (a i) = 0} := by
  classical
  cases nonempty_fintype σ; obtain ⟨v₀, hv₀⟩ := hL; obtain ⟨F, hcompl⟩ := L.direction.exists_isCompl
  let pF := F.projectionOnto L.direction hcompl.symm; let bF := Module.finBasis ℝ F
  let φ : Fin (Module.finrank ℝ F) → ((σ → ℝ) →ᵃ[ℝ] ℝ) := fun i ↦
    { toFun := fun x ↦ (bF.coord i) (pF (x - v₀)), linear := (bF.coord i).comp pF,
      map_vadd' := fun v p ↦ by simp [vadd_eq_add, add_sub_assoc] }
  refine ⟨Module.finrank ℝ F, fun i ↦ linPolyOfAffine (φ i), fun i ↦ totalDegree_linPoly_le _ _, ?_⟩
  ext x; simp only [SetLike.mem_coe, Set.mem_ofPred_eq, eval_linPolyOfAffine, φ, AffineMap.coe_mk]
  rw [show x ∈ L ↔ x - v₀ ∈ L.direction from ⟨fun hx ↦ AffineSubspace.vsub_mem_direction hx hv₀,
    fun hx ↦ by simpa only [vadd_eq_add, sub_add_cancel] using
      AffineSubspace.vadd_mem_of_mem_direction hx hv₀⟩,
    ← Submodule.projectionOnto_apply_eq_zero_iff hcompl.symm]
  exact ⟨fun h0 i ↦ by rw [h0, map_zero], fun hc ↦ bF.repr.injective (Finsupp.ext fun i ↦ by
    simpa [Module.Basis.coord_apply] using hc i)⟩

end PrivateHelpers

/-! ### Bounded-degree sums of squares modulo an ideal -/

section KSosMod

variable {σ : Type*}

/-- A polynomial `f : MvPolynomial σ ℝ` is a *bounded-degree sum of squares modulo an ideal* `I`
at relaxation order `k : ℕ` if `f - s ∈ I` for some `s` with `IsBoundedDegreeSOS k s`. -/
def IsKSosMod (k : ℕ) (I : Ideal (MvPolynomial σ ℝ)) (f : MvPolynomial σ ℝ) : Prop :=
  ∃ s : MvPolynomial σ ℝ, IsBoundedDegreeSOS k s ∧ f - s ∈ I

/-- Definitional formula for `Optimization.SumOfSquares.IsKSosMod`. -/
theorem isKSosMod_def (k : ℕ) (I : Ideal (MvPolynomial σ ℝ)) (f : MvPolynomial σ ℝ) :
    IsKSosMod k I f = (∃ s : MvPolynomial σ ℝ, IsBoundedDegreeSOS k s ∧ f - s ∈ I) := by rfl

/-- Membership characterization for `Optimization.SumOfSquares.IsKSosMod`. -/
@[simp, grind =] theorem isKSosMod_iff {k : ℕ} {I : Ideal (MvPolynomial σ ℝ)}
    {f : MvPolynomial σ ℝ} :
    IsKSosMod k I f ↔ ∃ s : MvPolynomial σ ℝ, IsBoundedDegreeSOS k s ∧ f - s ∈ I := Iff.rfl

/-- Every polynomial in `I` is a bounded-degree sum of squares modulo `I` at every order `k`. -/
theorem IsKSosMod.of_mem_ideal {k : ℕ} {I : Ideal (MvPolynomial σ ℝ)} {f : MvPolynomial σ ℝ}
    (hf : f ∈ I) : IsKSosMod k I f :=
  ⟨0, isBoundedDegreeSOS_zero k, by simpa only [sub_zero] using hf⟩

/-- Every bounded-degree sum of squares of half-degree `k` satisfies `IsKSosMod k I`. -/
theorem IsBoundedDegreeSOS.isKSosMod {k : ℕ} (I : Ideal (MvPolynomial σ ℝ))
    {s : MvPolynomial σ ℝ} (hs : IsBoundedDegreeSOS k s) : IsKSosMod k I s :=
  ⟨s, hs, by simpa only [sub_self] using I.zero_mem⟩

/-- Monotonicity of `IsKSosMod` in the relaxation order `k`. -/
theorem IsKSosMod.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {I : Ideal (MvPolynomial σ ℝ)}
    {f : MvPolynomial σ ℝ} (hf : IsKSosMod k₁ I f) : IsKSosMod k₂ I f :=
  let ⟨s, hs, hmem⟩ := hf; ⟨s, hs.mono hk, hmem⟩

/-- `IsKSosMod k I` is closed under polynomial addition. -/
theorem IsKSosMod.add {k : ℕ} {I : Ideal (MvPolynomial σ ℝ)} {f g : MvPolynomial σ ℝ}
    (hf : IsKSosMod k I f) (hg : IsKSosMod k I g) : IsKSosMod k I (f + g) := by
  obtain ⟨s₁, hs₁, h₁⟩ := hf; obtain ⟨s₂, hs₂, h₂⟩ := hg
  exact ⟨s₁ + s₂, hs₁.add hs₂,
    (show f + g - (s₁ + s₂) = (f - s₁) + (g - s₂) by ring) ▸ I.add_mem h₁ h₂⟩

/-- `IsKSosMod k I` is closed under nonnegative real scalar multiplication. -/
theorem IsKSosMod.smul {k : ℕ} {I : Ideal (MvPolynomial σ ℝ)} {c : ℝ} (hc : 0 ≤ c)
    {f : MvPolynomial σ ℝ} (hf : IsKSosMod k I f) : IsKSosMod k I (c • f) := by
  obtain ⟨s, hs, hmem⟩ := hf
  exact ⟨c • s, hs.smul hc, by rw [← smul_sub, Algebra.smul_def]; exact I.mul_mem_left _ hmem⟩

/-- Every polynomial satisfying `IsKSosMod k I f` evaluates nonnegatively on `zeroLocus ℝ I`. -/
theorem IsKSosMod.eval_nonneg {k : ℕ} {I : Ideal (MvPolynomial σ ℝ)} {f : MvPolynomial σ ℝ}
    (hf : IsKSosMod k I f) {x : σ → ℝ} (hx : x ∈ MvPolynomial.zeroLocus ℝ I) :
    0 ≤ MvPolynomial.eval x f := by
  obtain ⟨s, hs, hmem⟩ := hf
  have h0 : MvPolynomial.eval x (f - s) = 0 := by
    simpa only [aeval_eq_eval] using (MvPolynomial.mem_zeroLocus_iff.mp hx) (f - s) hmem
  rw [map_sub, sub_eq_zero] at h0; exact h0 ▸ hs.eval_nonneg x

end KSosMod

/-! ### The theta-body relaxation hierarchy -/

section ThetaBody

variable {σ : Type*}

/-- The `k`-th **theta body** `TH_k(I)` of an ideal `I : Ideal (MvPolynomial σ ℝ)`, consisting of
all points `x : σ → ℝ` where every affine polynomial `f` (`f.totalDegree ≤ 1`) that is a
`k`-SOS modulo `I` evaluates nonnegatively. -/
def thetaBody (k : ℕ) (I : Ideal (MvPolynomial σ ℝ)) : Set (σ → ℝ) :=
  {x : σ → ℝ | ∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ 1 → IsKSosMod k I f →
    0 ≤ MvPolynomial.eval x f}

/-- Definitional formula for `Optimization.SumOfSquares.thetaBody`. -/
theorem thetaBody_def (k : ℕ) (I : Ideal (MvPolynomial σ ℝ)) :
    thetaBody k I = {x : σ → ℝ | ∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ 1 →
      IsKSosMod k I f → 0 ≤ MvPolynomial.eval x f} := by rfl

/-- Membership characterization for `Optimization.SumOfSquares.thetaBody`. -/
@[simp, grind =] theorem mem_thetaBody_iff {k : ℕ} {I : Ideal (MvPolynomial σ ℝ)} {x : σ → ℝ} :
    x ∈ thetaBody k I ↔ ∀ f : MvPolynomial σ ℝ, f.totalDegree ≤ 1 →
      IsKSosMod k I f → 0 ≤ MvPolynomial.eval x f := Iff.rfl

/-- The theta-body hierarchy is antitone in the relaxation order `k`. -/
theorem thetaBody_antitone (I : Ideal (MvPolynomial σ ℝ)) : Antitone (fun k ↦ thetaBody k I) :=
  fun _ _ hk _ hx f hf hmod ↦ hx f hf (hmod.mono hk)

/-- Every theta body `thetaBody k I` is closed in the product topology on `σ → ℝ`. -/
theorem isClosed_thetaBody (k : ℕ) (I : Ideal (MvPolynomial σ ℝ)) : IsClosed (thetaBody k I) := by
  rw [show thetaBody k I = ⋂ (f : MvPolynomial σ ℝ) (_ : f.totalDegree ≤ 1 ∧ IsKSosMod k I f),
    {x : σ → ℝ | 0 ≤ MvPolynomial.eval x f} by
      ext x; simp only [mem_thetaBody_iff, mem_iInter, mem_ofPred_eq, and_imp]]
  exact isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (MvPolynomial.continuous_eval f)

/-- Every theta body `thetaBody k I` is convex in `σ → ℝ`. -/
theorem convex_thetaBody (k : ℕ) (I : Ideal (MvPolynomial σ ℝ)) : Convex ℝ (thetaBody k I) :=
  fun x hx y hy a b ha hb hab f hf hmod ↦ by
    rw [eval_convexCombo_of_totalDegree_le_one hf x y hab]
    exact add_nonneg (mul_nonneg ha (hx f hf hmod)) (mul_nonneg hb (hy f hf hmod))

/-- The real variety `MvPolynomial.zeroLocus ℝ I` is contained in every `thetaBody k I`. -/
theorem zeroLocus_subset_thetaBody (k : ℕ) (I : Ideal (MvPolynomial σ ℝ)) :
    MvPolynomial.zeroLocus ℝ I ⊆ thetaBody k I := fun _ hx _ _ hmod ↦ hmod.eval_nonneg hx

/-- The closed convex hull of `MvPolynomial.zeroLocus ℝ I` is contained in every `thetaBody k I`. -/
theorem closure_convexHull_zeroLocus_subset_thetaBody (k : ℕ) (I : Ideal (MvPolynomial σ ℝ)) :
    closure (convexHull ℝ (MvPolynomial.zeroLocus ℝ I)) ⊆ thetaBody k I :=
  closure_minimal (convexHull_min (zeroLocus_subset_thetaBody k I) (convex_thetaBody k I))
    (isClosed_thetaBody k I)

end ThetaBody

/-! ### Theta-exactness and 2-level point sets -/

section ExactAndTwoLevel

variable {σ : Type*}

/-- An ideal `I : Ideal (MvPolynomial σ ℝ)` is *`TH_k`-exact* (`IsThetaExact k I`) if its `k`-th
theta body equals the closed convex hull of its real variety `MvPolynomial.zeroLocus ℝ I`. -/
def IsThetaExact (k : ℕ) (I : Ideal (MvPolynomial σ ℝ)) : Prop :=
  thetaBody k I = closure (convexHull ℝ (MvPolynomial.zeroLocus ℝ I))

/-- Definitional formula for `Optimization.SumOfSquares.IsThetaExact`. -/
theorem isThetaExact_def (k : ℕ) (I : Ideal (MvPolynomial σ ℝ)) :
    IsThetaExact k I = (thetaBody k I = closure (convexHull ℝ (MvPolynomial.zeroLocus ℝ I))) := by
  rfl

/-- Unfolding characterization for `Optimization.SumOfSquares.IsThetaExact`. -/
@[simp, grind =] theorem isThetaExact_iff {k : ℕ} {I : Ideal (MvPolynomial σ ℝ)} :
    IsThetaExact k I ↔ thetaBody k I = closure (convexHull ℝ (MvPolynomial.zeroLocus ℝ I)) :=
  Iff.rfl

/-- For finite real varieties, `IsThetaExact k I` reduces to equality with `convexHull ℝ`. -/
theorem isThetaExact_iff_eq_convexHull_of_finite {k : ℕ} {I : Ideal (MvPolynomial σ ℝ)}
    (hfin : (MvPolynomial.zeroLocus ℝ I).Finite) :
    IsThetaExact k I ↔ thetaBody k I = convexHull ℝ (MvPolynomial.zeroLocus ℝ I) := by
  rw [isThetaExact_iff, (hfin.isClosed_convexHull ℝ).closure_eq]

/-- A subset `V ⊆ σ → ℝ` is *2-level* (`IsTwoLevel V`) if `convexHull ℝ V` is cut out by finitely
many affine inequalities `0 ≤ eval x (g j)` such that each `g j` takes at most two values on `V`. -/
def IsTwoLevel (V : Set (σ → ℝ)) : Prop :=
  ∃ (m : ℕ) (g : Fin m → MvPolynomial σ ℝ),
    (∀ j, (g j).totalDegree ≤ 1) ∧
    convexHull ℝ V = {x : σ → ℝ | ∀ j, 0 ≤ MvPolynomial.eval x (g j)} ∧
    ∀ j, ∃ α : ℝ, ∀ x ∈ V, MvPolynomial.eval x (g j) = 0 ∨ MvPolynomial.eval x (g j) = α

/-- Definitional formula for `Optimization.SumOfSquares.IsTwoLevel`. -/
theorem isTwoLevel_def (V : Set (σ → ℝ)) :
    IsTwoLevel V = (∃ (m : ℕ) (g : Fin m → MvPolynomial σ ℝ), (∀ j, (g j).totalDegree ≤ 1) ∧
      convexHull ℝ V = {x : σ → ℝ | ∀ j, 0 ≤ MvPolynomial.eval x (g j)} ∧
      ∀ j, ∃ α : ℝ, ∀ x ∈ V, MvPolynomial.eval x (g j) = 0 ∨ MvPolynomial.eval x (g j) = α) := by
  rfl

/-- Unfolding characterization for `Optimization.SumOfSquares.IsTwoLevel`. -/
@[simp, grind =] theorem isTwoLevel_iff {V : Set (σ → ℝ)} :
    IsTwoLevel V ↔ ∃ (m : ℕ) (g : Fin m → MvPolynomial σ ℝ), (∀ j, (g j).totalDegree ≤ 1) ∧
      convexHull ℝ V = {x : σ → ℝ | ∀ j, 0 ≤ MvPolynomial.eval x (g j)} ∧
      ∀ j, ∃ α : ℝ, ∀ x ∈ V, MvPolynomial.eval x (g j) = 0 ∨ MvPolynomial.eval x (g j) = α :=
  Iff.rfl

/-- `IsTwoLevel` is invariant under affine equivalences between finite-dimensional coordinate
spaces. -/
theorem IsTwoLevel.of_affineEquiv {τ : Type*} [Finite σ] [Finite τ]
    {V : Set (σ → ℝ)} (e : (σ → ℝ) ≃ᵃ[ℝ] (τ → ℝ)) (hV : IsTwoLevel V) :
    IsTwoLevel (e '' V) := by
  classical
  cases nonempty_fintype σ; cases nonempty_fintype τ; obtain ⟨m, g, hdeg, hconv, h2⟩ := hV
  let g' : Fin m → MvPolynomial τ ℝ := fun j ↦
    linPolyOfAffine ((affineOfPoly (g j) (hdeg j)).comp e.symm.toAffineMap)
  have hev (j : Fin m) (y : τ → ℝ) : eval y (g' j) = eval (e.symm y) (g j) := by
    simp [g', eval_linPolyOfAffine, affineOfPoly]
  refine ⟨m, g', fun j ↦ totalDegree_linPoly_le _ _, ?_, fun j ↦ ?_⟩
  · have himg : convexHull ℝ (e '' V) = e '' convexHull ℝ V := by
      simpa [AffineEquiv.coe_toAffineMap] using (e.toAffineMap.image_convexHull V).symm
    rw [himg, hconv]; ext y; simp only [mem_image, mem_ofPred_eq, hev]
    exact ⟨fun ⟨x, hx, hxy⟩ j ↦ by simpa [← hxy] using hx j, fun hy ↦ ⟨e.symm y, hy, by simp⟩⟩
  · obtain ⟨α, hα⟩ := h2 j
    exact ⟨α, by rintro y ⟨x, hx, rfl⟩; simpa only [hev, e.symm_apply_apply] using hα x hx⟩

private lemma isTwoLevel_of_fintype {ι : Type*} [Finite ι] {V : Set (σ → ℝ)}
    (g : ι → MvPolynomial σ ℝ) (hdeg : ∀ j, (g j).totalDegree ≤ 1)
    (hconv : convexHull ℝ V = {x : σ → ℝ | ∀ j, 0 ≤ eval x (g j)})
    (htwo : ∀ j, ∃ α : ℝ, ∀ x ∈ V, eval x (g j) = 0 ∨ eval x (g j) = α) : IsTwoLevel V := by
  let _ := Fintype.ofFinite ι; let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun j ↦ g (e.symm j), fun j ↦ hdeg _, ?_, fun j ↦ htwo _⟩
  rw [hconv]; ext x; simpa only [Set.mem_ofPred_eq] using e.symm.forall_congr_right.symm

private lemma isTwoLevel_empty : IsTwoLevel (∅ : Set (σ → ℝ)) := by
  refine ⟨1, fun _ ↦ -1, fun _ ↦ (totalDegree_neg_le 1).trans (by simp), ?_,
    fun _ ↦ ⟨0, fun _ hx ↦ False.elim hx⟩⟩
  rw [convexHull_empty]; ext x; simp [show ¬ ((0 : ℝ) ≤ -1) by norm_num]

private lemma isTwoLevel_singleton [Finite σ] (v₀ : σ → ℝ) : IsTwoLevel ({v₀} : Set (σ → ℝ)) := by
  classical
  cases nonempty_fintype σ
  let g : σ ⊕ σ → MvPolynomial σ ℝ := Sum.elim (fun i ↦ X i - C (v₀ i)) (fun i ↦ C (v₀ i) - X i)
  refine isTwoLevel_of_fintype g (fun j ↦ ?_) ?_ (fun j ↦ ⟨0, fun v hv ↦ by
    rw [mem_singleton_iff] at hv; subst hv; left; rcases j with i | i <;> simp [g]⟩)
  · rcases j with i | i <;> exact (totalDegree_sub_le' _ _).trans (by simp [totalDegree_X])
  · rw [convexHull_singleton]; ext x; simp only [mem_singleton_iff, mem_ofPred_eq]
    refine ⟨fun hx j ↦ by subst hx; rcases j with i | i <;> simp [g], fun hx ↦ funext fun i ↦ ?_⟩
    have h1 := hx (Sum.inl i); have h2 := hx (Sum.inr i)
    simp only [g, Sum.elim_inl, Sum.elim_inr, map_sub, eval_X, eval_C] at h1 h2; linarith

end ExactAndTwoLevel

/-! ### Gouveia–Parrilo–Thomas compressed characterization theorem -/

section ThetaExactOne

private lemma vanish_iff_mem_of_isReal {σ : Type*} [Finite σ] {I : Ideal (MvPolynomial σ ℝ)}
    (hI : I.IsReal) {p : MvPolynomial σ ℝ} :
    p ∈ I ↔ ∀ x ∈ MvPolynomial.zeroLocus ℝ I, eval x p = 0 := by
  conv_lhs =>
    rw [← Ideal.isReal_iff_realRadical_eq_self.mp hI,
      ← MvPolynomial.vanishingIdeal_zeroLocus_eq_realRadical]
  simp only [MvPolynomial.mem_vanishingIdeal_iff, aeval_eq_eval]

private lemma isThetaExact_one_of_isTwoLevel {σ : Type*} [Finite σ]
    {I : Ideal (MvPolynomial σ ℝ)} (hI : I.IsReal) (hfin : (MvPolynomial.zeroLocus ℝ I).Finite)
    (h2 : IsTwoLevel (MvPolynomial.zeroLocus ℝ I)) : IsThetaExact 1 I := by
  rw [isThetaExact_iff_eq_convexHull_of_finite hfin]
  refine Subset.antisymm ?_
    (subset_closure.trans (closure_convexHull_zeroLocus_subset_thetaBody 1 I))
  set V := MvPolynomial.zeroLocus ℝ I; by_cases hV : V.Nonempty
  · obtain ⟨m, g, hdeg, hconv, htwo⟩ := h2
    intro x hx; rw [hconv]; intro j; refine hx (g j) (hdeg j) ?_; obtain ⟨α, hα⟩ := htwo j
    by_cases hα0 : α ≤ 0
    · refine IsKSosMod.of_mem_ideal ((vanish_iff_mem_of_isReal hI).mpr fun v hv ↦ ?_)
      have hv0 : 0 ≤ eval v (g j) := (hconv ▸ subset_convexHull ℝ V hv) j
      rcases hα v hv with h0 | hval <;> linarith
    · push Not at hα0
      refine ⟨(C (1 / Real.sqrt α) * g j) ^ 2, isBoundedDegreeSOS_sq ((totalDegree_mul _ _).trans
        (by rw [totalDegree_C, zero_add]; exact hdeg j)),
        (vanish_iff_mem_of_isReal hI).mpr fun v hv ↦ ?_⟩
      rw [map_sub, map_pow, map_mul, eval_C, mul_pow, div_pow, one_pow, Real.sq_sqrt hα0.le,
        one_div]
      rcases hα v hv with h0 | hval <;> [simp [h0]; (rw [hval]; field_simp [hα0.ne']; ring)]
  · rw [Set.not_nonempty_iff_eq_empty] at hV; intro x hx; exfalso
    have hneg1 : (-1 : MvPolynomial σ ℝ) ∈ I := (vanish_iff_mem_of_isReal hI).mpr
      fun v hv ↦ False.elim (by change v ∈ V at hv; rw [hV] at hv; exact hv)
    have hev := hx (-1) ((totalDegree_neg_le 1).trans (by simp)) (IsKSosMod.of_mem_ideal hneg1)
    simp only [map_neg, map_one] at hev; linarith

private lemma isClosed_linKSos {σ : Type*} [Fintype σ]
    {I : Ideal (MvPolynomial σ ℝ)} (hI : I.IsReal)
    (hfin : (MvPolynomial.zeroLocus ℝ I).Finite) (hne : (MvPolynomial.zeroLocus ℝ I).Nonempty) :
    IsClosed {p : ℝ × (σ → ℝ) | IsKSosMod 1 I (linPoly p.1 p.2)} := by
  classical
  let V := MvPolynomial.zeroLocus ℝ I; let _ : Fintype V := hfin.fintype
  let res : (ℝ × (σ → ℝ)) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun p v ↦ eval v.val (linPoly p.1 p.2),
      map_add' := fun p q ↦ by ext v; simp [eval_linPoly, add_dotProduct]; ring,
      map_smul' := fun c p ↦ by ext v; simp [eval_linPoly, smul_dotProduct]; ring }
  let W := LinearMap.range res; let sqMap : W → (V → ℝ) := fun w v ↦ (w.val v) ^ 2
  let S_unit : Set (V → ℝ) := sqMap '' Metric.sphere (0 : W) 1
  let C_unit : Set (V → ℝ) := convexHull ℝ S_unit
  have hC_compact : IsCompact C_unit := ((isCompact_sphere (0 : W) 1).image
    (continuous_pi fun v ↦ ((continuous_apply v).comp continuous_subtypeVal).pow 2)).convexHull
  have hS_ne : S_unit.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hne
    have hW_nt : Nontrivial W := ⟨⟨res (1, 0), LinearMap.mem_range_self _ _⟩, 0, fun h ↦ by
      simpa [res, eval_linPoly] using congrFun (congrArg Subtype.val h) ⟨v₀, hv₀⟩⟩
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    exact ⟨sqMap (‖w‖⁻¹ • w), ‖w‖⁻¹ • w, by rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)], rfl⟩
  have hsum_ge_one : ∀ c ∈ C_unit, (1 : ℝ) ≤ ∑ v : V, c v := convexHull_min
    (t := {f : V → ℝ | (1 : ℝ) ≤ ∑ v : V, f v}) (by
      rintro _ ⟨w, hw, rfl⟩
      have hnorm : ¬ ‖w.val‖ < 1 := not_lt.mpr (by
        rw [Metric.mem_sphere, dist_zero_right] at hw; exact hw.symm.le)
      obtain ⟨v₁, hv₁⟩ : ∃ v : V, 1 ≤ |w.val v| := by
        by_contra! hall; exact hnorm ((pi_norm_lt_iff zero_lt_one).mpr hall)
      exact (by nlinarith [sq_abs (w.val v₁)] : (1 : ℝ) ≤ sqMap w v₁).trans
        (Finset.single_le_sum (fun v _ ↦ sq_nonneg (w.val v)) (Finset.mem_univ v₁)))
    (fun f hf g hg a b ha hb _ ↦ by
      change (1 : ℝ) ≤ ∑ v : V, (a * f v + b * g v)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      nlinarith [show (1 : ℝ) ≤ ∑ v : V, f v from hf, show (1 : ℝ) ≤ ∑ v : V, g v from hg])
  let cone_sq : Set (V → ℝ) := {f : V → ℝ | ∃ t : ℝ, 0 ≤ t ∧ ∃ c ∈ C_unit, f = t • c}
  have hcone_closed : IsClosed cone_sq := by
    rw [← closure_eq_iff_isClosed]; refine Subset.antisymm (fun f hf ↦ ?_) subset_closure
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hf
    obtain ⟨M, _, hM⟩ := (Metric.isBounded_range_of_tendsto u hu_lim).exists_pos_norm_le
    choose t ht_nn c hc_mem huc using (hu_mem : ∀ n, ∃ t : ℝ, 0 ≤ t ∧ ∃ c ∈ C_unit, u n = t • c)
    have htc_mem (n : ℕ) : (t n, c n) ∈ Set.Icc (0 : ℝ) ((Fintype.card V : ℝ) * M) ×ˢ C_unit :=
      ⟨⟨ht_nn n, calc t n ≤ t n * ∑ v : V, c n v :=
          le_mul_of_one_le_right (ht_nn n) (hsum_ge_one _ (hc_mem n))
        _ = ∑ v : V, u n v := by simp [Finset.mul_sum, huc n]
        _ ≤ ∑ _ : V, ‖u n‖ := Finset.sum_le_sum fun v _ ↦
          (le_abs_self _).trans (norm_le_pi_norm (u n) v)
        _ ≤ (Fintype.card V : ℝ) * M := by
          simpa [nsmul_eq_mul] using
            mul_le_mul_of_nonneg_left (hM (u n) ⟨n, rfl⟩) (Nat.cast_nonneg _)⟩,
        hc_mem n⟩
    obtain ⟨⟨t₀, c₀⟩, ⟨⟨ht₀, _⟩, hc₀⟩, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_Icc.prod hC_compact).tendsto_subseq htc_mem
    have hlim1 : Tendsto (fun n ↦ u (φ n)) atTop (𝓝 (t₀ • c₀)) := by
      simpa only [← huc, Function.comp_apply] using
        ((continuous_fst.tendsto _).comp hφ_lim).smul ((continuous_snd.tendsto _).comp hφ_lim)
    exact ⟨t₀, ht₀, c₀, hc₀, tendsto_nhds_unique (hu_lim.comp hφ_mono.tendsto_atTop) hlim1⟩
  have hpre : {p : ℝ × (σ → ℝ) | IsKSosMod 1 I (linPoly p.1 p.2)} = res ⁻¹' cone_sq := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_preimage]; constructor
    · rintro ⟨s, ⟨m, h, hdeg, rfl⟩, hmem⟩
      have hvan := (vanish_iff_mem_of_isReal hI).mp hmem
      let w : Fin m → W := fun j ↦ ⟨res (polyCoords (h j)), LinearMap.mem_range_self _ _⟩
      have hres_eq : res p = ∑ j : Fin m, sqMap (w j) := by
        ext v; have hv0 := hvan v.val v.property; rw [map_sub, sub_eq_zero, map_sum] at hv0
        simp only [Finset.sum_apply, sqMap, w, res, LinearMap.coe_mk, AddHom.coe_mk, hv0]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [map_pow, ← eq_linPoly_of_totalDegree_le_one (hdeg j)]
      rw [hres_eq]; let T : ℝ := ∑ j : Fin m, ‖w j‖ ^ 2; obtain ⟨c₀, hc₀⟩ := hS_ne
      rcases eq_or_lt_of_le (Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖w j‖) with hT0 | hT_pos
      · have hw0 : ∀ j : Fin m, w j = 0 := fun j ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hT0.symm j
            (Finset.mem_univ j)))
        exact ⟨0, le_rfl, c₀, subset_convexHull ℝ S_unit hc₀, by
          rw [zero_smul]; exact Finset.sum_eq_zero fun j _ ↦ by ext v; simp [sqMap, hw0 j]⟩
      · let u : Fin m → (V → ℝ) := fun j ↦ if w j = 0 then c₀ else sqMap (‖w j‖⁻¹ • w j)
        refine ⟨T, hT_pos.le, ∑ j : Fin m, (‖w j‖ ^ 2 / T) • u j,
          mem_convexHull_of_exists_fintype _ u (fun j ↦ div_nonneg (sq_nonneg _) hT_pos.le)
            (by rw [← Finset.sum_div, div_self hT_pos.ne']) (fun j ↦ by
              dsimp [u]; split_ifs with hw
              · exact hc₀
              · exact ⟨‖w j‖⁻¹ • w j, by rw [Metric.mem_sphere, dist_zero_right, norm_smul,
                  norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)], rfl⟩) rfl, ?_⟩
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul, mul_div_cancel₀ _ hT_pos.ne']; dsimp [u]; split_ifs with hw
        · ext v; simp [sqMap, hw]
        · ext v; have hnz := norm_ne_zero_iff.mpr hw
          simp only [sqMap, Pi.smul_apply, smul_eq_mul, Submodule.coe_smul]
          rw [mul_pow, inv_pow, show ‖(w j : V → ℝ)‖ = ‖w j‖ from rfl]; field_simp [hnz]
    · rintro ⟨t, ht, c, hc_mem, hres_eq⟩
      obtain ⟨ι, _, μ, u, hμ_nn, _, hu_mem, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hc_mem
      choose q hq_eq using fun i : ι ↦ (by
        obtain ⟨⟨y, q, hq⟩, _, hu⟩ := hu_mem i; exact ⟨q, by rw [← hu]; simp [sqMap, hq]⟩ :
          ∃ q : ℝ × (σ → ℝ), sqMap ⟨res q, LinearMap.mem_range_self _ _⟩ = u i)
      let e := Fintype.equivFin ι
      let h : Fin (Fintype.card ι) → MvPolynomial σ ℝ := fun j ↦
        C (Real.sqrt (t * μ (e.symm j))) * linPoly (q (e.symm j)).1 (q (e.symm j)).2
      refine ⟨∑ j, h j ^ 2, ⟨_, h, fun j ↦ (totalDegree_mul _ _).trans
        (by rw [totalDegree_C, zero_add]; exact totalDegree_linPoly_le _ _), rfl⟩,
        (vanish_iff_mem_of_isReal hI).mpr fun v hv ↦ ?_⟩
      have hv_res := congrFun hres_eq ⟨v, hv⟩
      simp only [res, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply] at hv_res
      rw [map_sub, sub_eq_zero, map_sum, hv_res, Finset.mul_sum]
      refine (Fintype.sum_equiv e.symm _ _ fun j ↦ ?_).symm
      have hq := congrFun (hq_eq (e.symm j)) ⟨v, hv⟩
      simp only [sqMap, res, LinearMap.coe_mk, AddHom.coe_mk] at hq
      simp only [h, map_pow, map_mul, eval_C, mul_pow,
        Real.sq_sqrt (mul_nonneg ht (hμ_nn (e.symm j))), ← hq]; ring
  rw [hpre]; exact hcone_closed.preimage res.continuous_of_finiteDimensional

private lemma isKSosMod_one_iff_forall_eval_nonneg {σ : Type*} [Finite σ]
    {I : Ideal (MvPolynomial σ ℝ)} (hI : I.IsReal) (hfin : (MvPolynomial.zeroLocus ℝ I).Finite)
    (hne : (MvPolynomial.zeroLocus ℝ I).Nonempty) (hExact : IsThetaExact 1 I)
    {g : MvPolynomial σ ℝ} (hg : g.totalDegree ≤ 1) :
    IsKSosMod 1 I g ↔ ∀ v ∈ MvPolynomial.zeroLocus ℝ I, 0 ≤ eval v g := by
  classical
  cases nonempty_fintype σ; refine ⟨fun hmod v hv ↦ hmod.eval_nonneg hv, fun hpos ↦ ?_⟩
  let V := MvPolynomial.zeroLocus ℝ I
  let K_lin : Set (ℝ × (σ → ℝ)) := {p | IsKSosMod 1 I (linPoly p.1 p.2)}
  have hK_convex : Convex ℝ K_lin := fun p₁ hp₁ p₂ hp₂ a b ha hb _ ↦ by
    change IsKSosMod 1 I (linPoly (a • p₁ + b • p₂).1 (a • p₁ + b • p₂).2)
    rw [show linPoly (a • p₁ + b • p₂).1 (a • p₁ + b • p₂).2 =
      a • linPoly p₁.1 p₁.2 + b • linPoly p₂.1 p₂.2 by
        simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
          linPoly_add, linPoly_smul]]
    exact (hp₁.smul ha).add (hp₂.smul hb)
  let p₀ := polyCoords g; have hg_eq : g = linPoly p₀.1 p₀.2 := eq_linPoly_of_totalDegree_le_one hg
  rw [hg_eq]; by_contra hp₀_notMem
  obtain ⟨L, u, hLu, _⟩ :=
    geometric_hahn_banach_closed_point hK_convex (isClosed_linKSos hI hfin hne) hp₀_notMem
  have hu_pos : 0 < u := by simpa only [map_zero] using hLu 0 (by
    change IsKSosMod 1 I (linPoly 0 0); rw [show linPoly 0 (0 : σ → ℝ) = 0 by simp [linPoly]]
    exact IsKSosMod.of_mem_ideal I.zero_mem)
  let M : StrongDual ℝ (ℝ × (σ → ℝ)) := -L
  have hM_nn : ∀ q ∈ K_lin, 0 ≤ M q := fun q hq ↦ neg_nonneg.mpr (by
    by_contra! hLq
    have hlt := hLu ((u / L q + 1) • q) (by
      change IsKSosMod 1 I (linPoly ((u / L q + 1) • q).1 ((u / L q + 1) • q).2)
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, linPoly_smul]
      exact hq.smul (add_pos (div_pos hu_pos hLq) one_pos).le)
    have hcancel : u / L q * L q = u := div_mul_cancel₀ u (ne_of_gt hLq)
    rw [map_smul, smul_eq_mul, add_mul, one_mul, hcancel] at hlt
    exact absurd hlt (not_lt.mpr (le_add_of_nonneg_right (show (0 : ℝ) ≤ L q from hLq.le))))
  have hMp₀ : M p₀ < 0 := by change -L p₀ < 0; linarith
  let lam0 : ℝ := M (1, 0); let y : σ → ℝ := fun i ↦ M (0, Pi.single i 1)
  have hM_apply (q : ℝ × (σ → ℝ)) : M q = lam0 * q.1 + y ⬝ᵥ q.2 := by
    let M2 : (σ → ℝ) →ₗ[ℝ] ℝ := (M : (ℝ × (σ → ℝ)) →ₗ[ℝ] ℝ).comp (LinearMap.inr ℝ ℝ (σ → ℝ))
    conv_lhs => rw [show q = q.1 • ((1 : ℝ), (0 : σ → ℝ)) + (0, q.2) from
      Prod.ext (by simp) (by simp), map_add, map_smul, smul_eq_mul, mul_comm]
    congr 1; exact (linearMap_dotProduct_single M2 q.2).symm
  have hlam0_nn : 0 ≤ lam0 := hM_nn (1, 0) (by
    change IsKSosMod 1 I (linPoly 1 0); rw [show linPoly 1 (0 : σ → ℝ) = 1 by simp [linPoly]]
    exact (isBoundedDegreeSOS_one 1).isKSosMod I)
  have htheta_eq : thetaBody 1 I = convexHull ℝ V :=
    (isThetaExact_iff_eq_convexHull_of_finite hfin).mp hExact
  rcases eq_or_lt_of_le hlam0_nn with hlam0_zero | hlam0_pos
  · have hy_nn : ∀ q ∈ K_lin, 0 ≤ y ⬝ᵥ q.2 := fun q hq ↦ by
      have hm := hM_nn q hq; rwa [hM_apply, ← hlam0_zero, zero_mul, zero_add] at hm
    have hyp₀ : y ⬝ᵥ p₀.2 < 0 := by
      have hm := hMp₀; rwa [hM_apply, ← hlam0_zero, zero_mul, zero_add] at hm
    have hy_ne : y ≠ 0 := fun hy0 ↦ by rw [hy0, zero_dotProduct] at hyp₀; exact lt_irrefl 0 hyp₀
    obtain ⟨v₀, hv₀⟩ := hne
    have hray : ∀ t : ℝ, 0 < t → v₀ + t • y ∈ convexHull ℝ V := fun t ht ↦ by
      rw [← htheta_eq]; intro f hf hmod; have hf_eq := eq_linPoly_of_totalDegree_le_one hf
      have h1 : 0 ≤ (polyCoords f).1 + (polyCoords f).2 ⬝ᵥ v₀ := by
        have hv := hmod.eval_nonneg hv₀; rwa [hf_eq, eval_linPoly] at hv
      have h2 : 0 ≤ (polyCoords f).2 ⬝ᵥ y := dotProduct_comm (polyCoords f).2 y ▸
        hy_nn (polyCoords f) (show IsKSosMod 1 I (linPoly _ _) from hf_eq ▸ hmod)
      rw [hf_eq, eval_linPoly, dotProduct_add, dotProduct_smul, smul_eq_mul]; nlinarith
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : σ → ℝ)).mp
      (hfin.isCompact_convexHull ℝ).isBounded
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
    let t : ℝ := (max R 0 + ‖v₀‖ + 1) / ‖y‖
    have hbd : ‖v₀ + t • y‖ ≤ R := by
      rw [← dist_zero_right]
      exact Metric.mem_closedBall.mp (hR (hray t (div_pos (by positivity) hyn)))
    have htri : ‖t • y‖ ≤ ‖v₀ + t • y‖ + ‖v₀‖ := by
      simpa only [add_sub_cancel_left] using norm_sub_le (v₀ + t • y) v₀
    have htv : ‖t • y‖ = max R 0 + ‖v₀‖ + 1 := by
      rw [norm_smul, Real.norm_of_nonneg (div_pos (by positivity) hyn).le,
        div_mul_cancel₀ _ hyn.ne']
    linarith [le_max_left R 0]
  · have hid (q : ℝ × (σ → ℝ)) : q.1 + lam0⁻¹ * (y ⬝ᵥ q.2) = lam0⁻¹ * M q := by
      rw [hM_apply]; field_simp [hlam0_pos.ne']
    have hx_conv : lam0⁻¹ • y ∈ convexHull ℝ V := htheta_eq ▸ fun f hf hmod ↦ by
      have hf_eq := eq_linPoly_of_totalDegree_le_one hf
      rw [hf_eq, eval_linPoly, dotProduct_smul, smul_eq_mul, dotProduct_comm _ y, hid]
      exact mul_nonneg (inv_nonneg.mpr hlam0_pos.le)
        (hM_nn (polyCoords f) (show IsKSosMod 1 I (linPoly _ _) from hf_eq ▸ hmod))
    have hnonneg : 0 ≤ eval (lam0⁻¹ • y) (linPoly p₀.1 p₀.2) :=
      (convexHull_min (fun v hv ↦ by change 0 ≤ eval v _; rw [← hg_eq]; exact hpos v hv)
        (convex_eval_nonneg (totalDegree_linPoly_le p₀.1 p₀.2))) hx_conv
    rw [eval_linPoly, dotProduct_smul, smul_eq_mul, dotProduct_comm p₀.2 y, hid p₀] at hnonneg
    linarith [mul_neg_of_pos_of_neg (inv_pos.mpr hlam0_pos) hMp₀]

private lemma isTwoLevel_of_isThetaExact_one {σ : Type*} [Finite σ]
    {I : Ideal (MvPolynomial σ ℝ)} (hI : I.IsReal)
    (hfin : (MvPolynomial.zeroLocus ℝ I).Finite) (hExact : IsThetaExact 1 I) :
    IsTwoLevel (MvPolynomial.zeroLocus ℝ I) := by
  classical
  cases nonempty_fintype σ; set V := MvPolynomial.zeroLocus ℝ I
  by_cases hV : V.Nonempty
  · have hK1 : ∀ g : MvPolynomial σ ℝ, g.totalDegree ≤ 1 →
        (IsKSosMod 1 I g ↔ ∀ v ∈ V, 0 ≤ eval v g) :=
      fun _ hg ↦ isKSosMod_one_iff_forall_eval_nonneg hI hfin hV hExact hg
    let E₀ : Submodule ℝ (σ → ℝ) := vectorSpan ℝ V
    have hE₀_dir : (affineSpan ℝ V).direction = E₀ := direction_affineSpan ℝ V
    let d : ℕ := Module.finrank ℝ E₀
    by_cases hd0 : d = 0
    · obtain ⟨v₀, hv₀⟩ := hV
      rw [show V = {v₀} from Subset.antisymm (fun x hx ↦ by
        have hdiff : x - v₀ ∈ E₀ := vsub_mem_vectorSpan ℝ hx hv₀
        rwa [Submodule.finrank_eq_zero.mp hd0, Submodule.mem_bot, sub_eq_zero] at hdiff)
        (singleton_subset_iff.mpr hv₀)]
      exact isTwoLevel_singleton v₀
    · have _ : NeZero d := ⟨hd0⟩; let S : Finset (σ → ℝ) := hfin.toFinset
      have hS_coe : (S : Set (σ → ℝ)) = V := hfin.coe_toFinset
      have hSne : S.Nonempty := Finset.coe_nonempty.mp (hS_coe.symm ▸ hV)
      let v_avg : σ → ℝ := S.centroid ℝ id
      have hv_avg_conv : v_avg ∈ convexHull ℝ V := hS_coe ▸ S.centroid_mem_convexHull hSne
      have hv_avg_span : v_avg ∈ affineSpan ℝ V := convexHull_subset_affineSpan V hv_avg_conv
      obtain ⟨F, hcompl⟩ := E₀.exists_isCompl
      let pE₀ := E₀.projectionOnto F hcompl; let e₀ := (Module.finBasis ℝ E₀).equivFun
      let Φ : (σ → ℝ) →ₗ[ℝ] (Fin d → ℝ) := e₀.toLinearMap.comp pE₀
      have hΦ_E₀ (y : σ → ℝ) (hy : y ∈ E₀) : Φ y = e₀ ⟨y, hy⟩ :=
        congrArg e₀ (E₀.projectionOnto_apply_of_mem_left hcompl hy)
      have hv_sub_E₀ : ∀ v ∈ V, v - v_avg ∈ E₀ := fun v hv ↦
        hE₀_dir ▸ AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ V hv) hv_avg_span
      let f : (σ → ℝ) → (Fin d → ℝ) := fun v ↦ Φ (v - v_avg)
      let Φ_aff : (σ → ℝ) →ᵃ[ℝ] (Fin d → ℝ) :=
        { toFun := f, linear := Φ, map_vadd' := fun v p ↦ by
            rw [vadd_eq_add, vadd_eq_add]; simp only [f, add_sub_assoc, map_add] }
      let V' : Finset (Fin d → ℝ) := S.image f
      have hV'_img : (V' : Set (Fin d → ℝ)) = Φ_aff '' V := by rw [← hS_coe]; simp [V', Φ_aff]
      have hspan_top : affineSpan ℝ (Φ_aff '' V) = ⊤ := by
        have hΦ_mem : ∀ y ∈ E₀, Φ y ∈ vectorSpan ℝ (Φ_aff '' V) := fun y hy ↦ by
          dsimp [E₀] at hy; rw [vectorSpan_def] at hy
          induction hy using Submodule.span_induction with
          | mem _ hz =>
            obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := hz
            rw [← show Φ_aff v₁ -ᵥ Φ_aff v₂ = Φ (v₁ -ᵥ v₂) by
              simp only [Φ_aff, f, vsub_eq_sub, ← map_sub, AffineMap.coe_mk,
                sub_sub_sub_cancel_right]]
            exact Submodule.subset_span ⟨Φ_aff v₁, ⟨v₁, hv₁, rfl⟩, Φ_aff v₂, ⟨v₂, hv₂, rfl⟩, rfl⟩
          | zero => simpa only [map_zero] using Submodule.zero_mem _
          | add _ _ _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
          | smul c _ _ hx => simpa only [map_smul] using Submodule.smul_mem _ c hx
        have h0_aff : (0 : Fin d → ℝ) ∈ affineSpan ℝ (Φ_aff '' V) :=
          convexHull_subset_affineSpan _ (by
            rw [← Φ_aff.image_convexHull]; exact ⟨v_avg, hv_avg_conv, by simp [Φ_aff, f]⟩)
        rw [eq_top_iff]; intro u _
        have hu_dir : u ∈ (affineSpan ℝ (Φ_aff '' V)).direction := by
          rw [direction_affineSpan]; have hy := hΦ_mem (e₀.symm u).val (e₀.symm u).property
          rwa [hΦ_E₀ _ (e₀.symm u).property, e₀.apply_symm_apply] at hy
        simpa only [vadd_eq_add, add_zero] using
          AffineSubspace.vadd_mem_of_mem_direction hu_dir h0_aff
      have h0_int : (0 : Fin d → ℝ) ∈ interior (convexHull ℝ (V' : Set (Fin d → ℝ))) := by
        obtain ⟨z₀, hz₀⟩ := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
          (hV'_img ▸ hspan_top)
        have hz₀' : z₀ ∈ Φ_aff '' convexHull ℝ (S : Set (σ → ℝ)) := by
          rw [Φ_aff.image_convexHull, hS_coe, ← hV'_img]; exact interior_subset hz₀
        obtain ⟨p, hp_conv, rfl⟩ := hz₀'
        obtain ⟨ε, hε, hq⟩ := S.exists_lineMap_centroid_mem_convexHull
          (convexHull_subset_affineSpan _ hp_conv)
        have hy_mem : (-ε) • Φ_aff p ∈ convexHull ℝ (V' : Set (Fin d → ℝ)) := by
          rw [hV'_img, ← hS_coe, ← Φ_aff.image_convexHull]
          refine ⟨AffineMap.lineMap p v_avg (1 + ε), hq, ?_⟩
          rw [Φ_aff.apply_lineMap, show Φ_aff v_avg = 0 by simp [Φ_aff, f],
            AffineMap.lineMap_apply_module']
          module
        have h0_eq : (ε / (1 + ε)) • Φ_aff p + (1 / (1 + ε)) • ((-ε) • Φ_aff p) = 0 := by
          rw [smul_smul, ← add_smul, show ε / (1 + ε) + 1 / (1 + ε) * -ε = 0 by field_simp; ring,
            zero_smul]
        exact h0_eq ▸ (convex_convexHull ℝ _).combo_interior_self_mem_interior hz₀ hy_mem
          (by positivity) (by positivity) (by field_simp; ring)
      obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
      let A : Matrix V' (Fin d) ℝ := Matrix.of fun v' i ↦ v'.val i
      let b : V' → ℝ := fun _ ↦ 1; let Q : Set (Fin d → ℝ) := A.halfspacePolyhedron b
      have hQ_mem (y : Fin d → ℝ) : y ∈ Q ↔ ∀ v' : V', v'.val ⬝ᵥ y ≤ 1 := by
        simp [Q, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Matrix.mulVec, A, b]
      have hQ_compact : IsCompact Q := by
        refine (isCompact_closedBall (0 : Fin d → ℝ) (ε / 2)⁻¹).of_isClosed_subset
          (A.isClosed_halfspacePolyhedron b) fun y hy ↦ ?_
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
        intro i
        have hconv_sub := convexHull_min (fun v' hv' ↦ (hQ_mem y).mp hy ⟨v', hv'⟩)
          (convex_dotProduct_le y 1)
        have hpm (s : ℝ) (hs : |s| ≤ 1) : ((s * (ε / 2)) • Pi.single i (1 : ℝ)) ⬝ᵥ y ≤ 1 :=
          hconv_sub (hε_ball (Metric.mem_ball.mpr (by
            rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_mul,
              abs_of_pos (half_pos hε_pos), Pi.norm_single, norm_one, mul_one]
            exact (mul_le_of_le_one_left (half_pos hε_pos).le hs).trans_lt (half_lt_self hε_pos))))
        have hpos1 := hpm 1 (by norm_num); have hneg1 := hpm (-1) (by norm_num)
        simp only [one_mul, neg_mul, smul_dotProduct, smul_eq_mul, single_dotProduct] at hpos1 hneg1
        have hmul : |(ε / 2) * y i| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [abs_mul, abs_of_pos (half_pos hε_pos)] at hmul
        simpa only [Real.norm_eq_abs, ← one_div] using (le_div_iff₀' (half_pos hε_pos)).mpr hmul
      let E_Q : Set (Fin d → ℝ) := Q.extremePoints ℝ
      let act : E_Q → Finset V' := fun w ↦ Finset.univ.filter fun v' ↦ (A *ᵥ w.val) v' = b v'
      have hact_inj : Function.Injective act := fun w₁ w₂ hact ↦ by
        have hzero (v' : V') (hv' : (A *ᵥ w₁.val) v' = b v') : (A *ᵥ (w₁.val - w₂.val)) v' = 0 := by
          have hv2 : v' ∈ act w₂ := hact ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v', hv'⟩
          rw [Matrix.mulVec_sub, Pi.sub_apply, hv', (Finset.mem_filter.mp hv2).2, sub_self]
        exact Subtype.ext (sub_eq_zero.mp
          ((Matrix.mem_extremePoints_halfspacePolyhedron_iff.mp w₁.property).2 (w₁.val -
              w₂.val) hzero))
      have hEQ_fin : E_Q.Finite := Set.finite_coe_iff.mp (Finite.of_injective act hact_inj)
      let _ : Fintype E_Q := hEQ_fin.fintype
      have hEQ_eq : convexHull ℝ E_Q = Q := by
        rw [← (hEQ_fin.isClosed_convexHull ℝ).closure_eq]
        exact closure_convexHull_extremePoints hQ_compact (A.convex_halfspacePolyhedron b)
      have hbipolar :
          convexHull ℝ (V' : Set (Fin d → ℝ)) = {u : Fin d → ℝ | ∀ w ∈ E_Q, u ⬝ᵥ w ≤ 1} := by
        refine Subset.antisymm (fun u hu w hw ↦ convexHull_min (fun v' hv' ↦ (hQ_mem w).mp
          (extremePoints_subset hw) ⟨v', hv'⟩) (convex_dotProduct_le w 1) hu) (fun u hu ↦ ?_)
        by_contra hu_not
        obtain ⟨L, s, hLs, hLu⟩ := geometric_hahn_banach_closed_point
          (convex_convexHull ℝ (V' : Set (Fin d → ℝ)))
          (V'.finite_toSet.isClosed_convexHull ℝ) hu_not
        have hs_pos : 0 < s := by simpa only [map_zero] using hLs 0 (interior_subset h0_int)
        let y : Fin d → ℝ := fun i ↦ s⁻¹ * L (Pi.single i 1)
        have hy_dot (x : Fin d → ℝ) : x ⬝ᵥ y = s⁻¹ * L x := by
          rw [dotProduct_comm, show y = s⁻¹ • (fun i ↦ L (Pi.single i 1)) from rfl,
            smul_dotProduct, smul_eq_mul]
          exact congrArg (s⁻¹ * ·) (linearMap_dotProduct_single (L : (Fin d → ℝ) →ₗ[ℝ] ℝ) x)
        have hyQ : y ∈ Q := (hQ_mem y).mpr fun v' ↦ by
          rw [hy_dot]; exact (inv_mul_le_one₀ hs_pos).mpr (hLs v'.val
              (subset_convexHull ℝ _ v'.property)).le
        have hconv_u : convexHull ℝ E_Q ⊆ {w : Fin d → ℝ | u ⬝ᵥ w ≤ 1} := convexHull_min
          (fun w hw ↦ hu w hw) (by simpa only [dotProduct_comm] using convex_dotProduct_le u 1)
        have hy_le : u ⬝ᵥ y ≤ 1 := hconv_u (hEQ_eq ▸ hyQ)
        rw [hy_dot] at hy_le; have h1 : 1 < s⁻¹ * L u := (one_lt_inv_mul₀ hs_pos).mpr hLu; linarith
      let Ψ : (Fin d → ℝ) →ᵃ[ℝ] (σ → ℝ) :=
        { toFun := fun u ↦ v_avg + (e₀.symm u).val, linear := E₀.subtype.comp e₀.symm.toLinearMap,
          map_vadd' := fun v p ↦ by
            simp only [vadd_eq_add, map_add, Submodule.coe_add, LinearMap.comp_apply,
              LinearEquiv.coe_toLinearMap, Submodule.coe_subtype]; ring }
      have hΨ_inv (x : σ → ℝ) (hx : x - v_avg ∈ E₀) : Ψ (Φ (x - v_avg)) = x := by
        change v_avg + (e₀.symm (Φ (x - v_avg))).val = x; rw [hΦ_E₀ _ hx, e₀.symm_apply_apply]; ring
      let ψ (w : E_Q) : (σ → ℝ) →ᵃ[ℝ] ℝ :=
        { toFun := fun x ↦ 1 - w.val ⬝ᵥ Φ (x - v_avg),
          linear := { toFun := fun v ↦ -(w.val ⬝ᵥ Φ v),
                      map_add' := fun u v ↦ by simp [map_add, dotProduct_add]; ring,
                      map_smul' := fun c u ↦ by simp [map_smul, dotProduct_smul, smul_eq_mul] },
          map_vadd' := fun v p ↦ by
            rw [vadd_eq_add, vadd_eq_add, add_sub_assoc, map_add, dotProduct_add]
            simp only [LinearMap.coe_mk, AddHom.coe_mk]; ring }
      let g_w (w : E_Q) : MvPolynomial σ ℝ := linPolyOfAffine (ψ w)
      have hg_nonneg (w : E_Q) : ∀ v ∈ V, 0 ≤ eval v (g_w w) := fun v hv ↦ by
        rw [eval_linPolyOfAffine]
        have hv' : f v ∈ V' := Finset.mem_image_of_mem f (Finset.mem_coe.mp (hS_coe.symm ▸ hv))
        have hle := (hQ_mem w.val).mp (extremePoints_subset w.property) ⟨f v, hv'⟩
        change 0 ≤ 1 - w.val ⬝ᵥ Φ (v - v_avg)
        rw [dotProduct_comm w.val (Φ (v - v_avg))]; exact sub_nonneg.mpr hle
      have hg_two : ∀ w : E_Q, ∃ α : ℝ, ∀ v ∈ V, eval v (g_w w) = 0 ∨ eval v (g_w w) = α := by
        intro w; obtain ⟨s, ⟨m, h, hh_deg, rfl⟩, hmem⟩ :=
          (hK1 (g_w w) (totalDegree_linPoly_le _ _)).mpr (hg_nonneg w)
        have hvan := (vanish_iff_mem_of_isReal hI).mp hmem
        have htwo_r : ∀ r : Fin m, ∃ c : ℝ, ∀ v ∈ V, eval v (h r) = c * eval v (g_w w) := by
          intro r; let ξ : (Fin d → ℝ) →ᵃ[ℝ] ℝ := (affineOfPoly (h r) (hh_deg r)).comp Ψ
          let c_r : ℝ := ξ 0; let a_r : Fin d → ℝ := fun i ↦ ξ.linear (Pi.single i 1)
          have hξ_apply (u : Fin d → ℝ) : ξ u = c_r + a_r ⬝ᵥ u :=
            affineMap_apply_eq_dotProduct ξ u
          have hzero_act (v' : V') (hv' : (A *ᵥ w.val) v' = b v') :
              (A *ᵥ (a_r + c_r • w.val)) v' = 0 := by
            obtain ⟨v, hvS, hfv⟩ := Finset.mem_image.mp v'.property; have hvV : v ∈ V :=
                hS_coe ▸ hvS
            have hwdot : v'.val ⬝ᵥ w.val = 1 := by simpa [A, b, Matrix.mulVec] using hv'
            have hg0 : eval v (g_w w) = 0 := by
              rw [eval_linPolyOfAffine]; simp only [ψ, AffineMap.coe_mk]
              rw [dotProduct_comm w.val, ← show f v = Φ (v - v_avg) from rfl, hfv, hwdot, sub_self]
            have hsum0 := hvan v hvV; rw [map_sub, sub_eq_zero, hg0, map_sum] at hsum0
            have hhr0 : eval v (h r) = 0 := sq_eq_zero_iff.mp (by
              simpa only [map_pow] using (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ by
                rw [map_pow]; exact sq_nonneg (eval v (h x))).mp hsum0.symm r (Finset.mem_univ r))
            have hξ0 : c_r + a_r ⬝ᵥ v'.val = 0 := by
              rw [← hξ_apply, show ξ v'.val = eval (Ψ v'.val) (h r) from rfl, ← hfv,
                hΨ_inv v (hv_sub_E₀ v hvV), hhr0]
            simp only [A, Matrix.mulVec, Matrix.of_apply, dotProduct_add, dotProduct_smul,
              smul_eq_mul, hwdot, mul_one]; rw [dotProduct_comm v'.val a_r]; linarith
          have ha_eq : a_r = -(c_r • w.val) := eq_neg_of_add_eq_zero_left
            ((Matrix.mem_extremePoints_halfspacePolyhedron_iff.mp w.property).2
              (a_r + c_r • w.val) hzero_act)
          refine ⟨c_r, fun v hvV ↦ ?_⟩
          have hΨv : eval v (h r) = ξ (Φ (v - v_avg)) := by
            change eval v (h r) = eval (Ψ (Φ (v - v_avg))) (h r); rw [hΨ_inv v (hv_sub_E₀ v hvV)]
          rw [hΨv, hξ_apply, ha_eq, neg_dotProduct, smul_dotProduct, smul_eq_mul,
            eval_linPolyOfAffine]; simp only [ψ, AffineMap.coe_mk]; ring
        choose c hc using htwo_r; let K : ℝ := ∑ r : Fin m, c r ^ 2
        refine ⟨if K = 0 then 0 else K⁻¹, fun v hvV ↦ ?_⟩
        have hsum := hvan v hvV; rw [map_sub, sub_eq_zero, map_sum] at hsum
        have hquad : eval v (g_w w) = K * eval v (g_w w) ^ 2 := by
          conv_lhs => rw [hsum]
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ ↦ by rw [map_pow, hc r v hvV, mul_pow]
        split_ifs with hK
        · left; rw [hquad, hK, zero_mul]
        · rcases mul_eq_zero.mp (by linarith : eval v (g_w w) * (1 - K * eval v (g_w w)) = 0) with
            h0 | h1
          · exact Or.inl h0
          · exact Or.inr (eq_inv_of_mul_eq_one_right (by linarith))
      obtain ⟨r_eq, a_eq, ha_deg, ha_L⟩ :=
        affineSubspace_eq_zeroSet_of_nonempty (affineSpan ℝ V) ⟨v_avg, hv_avg_span⟩
      have ha_van (i : Fin r_eq) {v : σ → ℝ} (hv : v ∈ V) : eval v (a_eq i) = 0 :=
        (ha_L ▸ subset_affineSpan ℝ V hv) i
      let G_idx := Sum.elim a_eq (Sum.elim (fun i ↦ -(a_eq i)) g_w)
      have hG_deg : ∀ j, (G_idx j).totalDegree ≤ 1 := fun j ↦ by
        rcases j with i | i | w <;>
          [exact ha_deg i; exact (totalDegree_neg_le _).trans (ha_deg i);
           exact totalDegree_linPoly_le _ _]
      refine isTwoLevel_of_fintype G_idx hG_deg ?_ fun j ↦ ?_
      · refine Subset.antisymm (convexHull_min (fun v hv j ↦ ?_) (fun x hx y hy a b ha hb hab j ↦
          convex_eval_nonneg (hG_deg j) (hx j) (hy j) ha hb hab)) (fun x hx ↦ ?_)
        · rcases j with i | i | w <;>
            [simp [G_idx, ha_van i hv]; simp [G_idx, ha_van i hv]; exact hg_nonneg w v hv]
        · have hx_span : x ∈ affineSpan ℝ V := by
            change x ∈ (affineSpan ℝ V : Set (σ → ℝ)); rw [ha_L]; intro i
            have h1 := hx (Sum.inl i); have h2 := hx (Sum.inr (Sum.inl i))
            simp only [G_idx, Sum.elim_inl, Sum.elim_inr, map_neg] at h1 h2; linarith
          have hx_E₀ : x - v_avg ∈ E₀ :=
            hE₀_dir ▸ AffineSubspace.vsub_mem_direction hx_span hv_avg_span
          have hΦx : Φ (x - v_avg) ∈ convexHull ℝ (V' : Set (Fin d → ℝ)) := by
            rw [hbipolar]; intro w hw
            have hgw := hx (Sum.inr (Sum.inr ⟨w, hw⟩))
            simp only [G_idx, Sum.elim_inr, g_w, eval_linPolyOfAffine, ψ, AffineMap.coe_mk] at hgw
            rw [dotProduct_comm]; linarith
          rw [hV'_img, ← Φ_aff.image_convexHull] at hΦx; obtain ⟨y, hy_conv, hy_eq⟩ := hΦx
          have hy_E₀ : y - v_avg ∈ E₀ := hE₀_dir ▸ AffineSubspace.vsub_mem_direction
            (convexHull_subset_affineSpan V hy_conv) hv_avg_span
          have hxy : y = x := by
            rw [← hΨ_inv y hy_E₀, ← hΨ_inv x hx_E₀, show Φ (y - v_avg) = Φ (x - v_avg) from hy_eq]
          rwa [← hxy]
      · rcases j with i | i | w
        · exact ⟨0, fun v hv ↦ Or.inl (ha_van i hv)⟩
        · exact ⟨0, fun v hv ↦ Or.inl (by simp [G_idx, ha_van i hv])⟩
        · exact hg_two w
  · rw [Set.not_nonempty_iff_eq_empty] at hV; rw [hV]; exact isTwoLevel_empty

/-- **Gouveia–Parrilo–Thomas Compressed Characterization Theorem**: for a real ideal
`I : Ideal (MvPolynomial σ ℝ)` (`I.IsReal`) in finitely many variables (`[Finite σ]`) with finite
real variety `MvPolynomial.zeroLocus ℝ I`, `I` is `TH_1`-exact if and only if
`MvPolynomial.zeroLocus ℝ I` is 2-level. -/
theorem isThetaExact_one_iff_isTwoLevel {σ : Type*} [Finite σ]
    {I : Ideal (MvPolynomial σ ℝ)} (hI : I.IsReal)
    (hfin : (MvPolynomial.zeroLocus ℝ I).Finite) :
    IsThetaExact 1 I ↔ IsTwoLevel (MvPolynomial.zeroLocus ℝ I) :=
  ⟨isTwoLevel_of_isThetaExact_one hI hfin, isThetaExact_one_of_isTwoLevel hI hfin⟩

end ThetaExactOne

/-! ### 2-levelness of 0/1 polytopes cut out by affine subspaces -/

section UnitCubeSubspace

/-- **Sullivant 0/1-Polytope 2-Level Theorem**: every 0/1 point set `V ⊆ σ → ℝ` whose convex hull
equals the intersection of an affine subspace `L` with the unit cube `[0, 1]^σ` is 2-level. -/
theorem isTwoLevel_of_eq_affineSubspace_inter_unitCube {σ : Type*} [Finite σ]
    {V : Set (σ → ℝ)} (hV01 : ∀ v ∈ V, ∀ i, v i = 0 ∨ v i = 1)
    (hL : ∃ L : AffineSubspace ℝ (σ → ℝ),
      convexHull ℝ V = (L : Set (σ → ℝ)) ∩ {x : σ → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1}) :
    IsTwoLevel V := by
  classical
  cases nonempty_fintype σ; by_cases hV : V.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hV; obtain ⟨L, hconv⟩ := hL
    have hv₀L : v₀ ∈ (L : Set (σ → ℝ)) := (hconv ▸ subset_convexHull ℝ V hv₀).1
    obtain ⟨r, a, hadeg, haL⟩ := affineSubspace_eq_zeroSet_of_nonempty L ⟨v₀, hv₀L⟩
    let g_idx := Sum.elim a (Sum.elim (fun i ↦ -(a i))
      (Sum.elim (fun i ↦ X i) (fun i ↦ 1 - X i)))
    refine isTwoLevel_of_fintype g_idx (fun j ↦ ?_) ?_ fun j ↦ ?_
    · rcases j with i | i | i | i <;>
        [exact hadeg i; exact (totalDegree_neg_le _).trans (hadeg i);
         exact (totalDegree_X i).le;
         exact (totalDegree_sub_le' _ _).trans (max_le (by simp) (totalDegree_X i).le)]
    · rw [hconv]; ext x; simp only [mem_inter_iff, haL, mem_ofPred_eq]
      refine ⟨fun ⟨hxL, hcube⟩ j ↦ ?_, fun hx ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
      · rcases j with i | i | i | i <;>
          [simp [g_idx, hxL i]; simp [g_idx, hxL i];
           simp [g_idx, (hcube i).1]; simp [g_idx, sub_nonneg.mpr (hcube i).2]]
      · have h1 := hx (Sum.inl i); have h2 := hx (Sum.inr (Sum.inl i))
        simp only [g_idx, Sum.elim_inl, Sum.elim_inr, map_neg] at h1 h2; linarith
      · have h1 := hx (Sum.inr (Sum.inr (Sum.inl i)))
        have h2 := hx (Sum.inr (Sum.inr (Sum.inr i)))
        simp only [g_idx, Sum.elim_inr, Sum.elim_inl, eval_X, map_sub, map_one] at h1 h2
        exact ⟨h1, sub_nonneg.mp h2⟩
    · rcases j with i | i | i | i
      · exact ⟨0, fun v hv ↦ Or.inl ((haL.subset (hconv ▸ subset_convexHull ℝ V hv).1) i)⟩
      · exact ⟨0, fun v hv ↦
          Or.inl (by simp [g_idx, (haL.subset (hconv ▸ subset_convexHull ℝ V hv).1) i])⟩
      · exact ⟨1, fun v hv ↦ by simpa [g_idx] using hV01 v hv i⟩
      · exact ⟨1, fun v hv ↦ by rcases hV01 v hv i with h0 | h0 <;> simp [g_idx, h0]⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hV; rw [hV]; exact isTwoLevel_empty

end UnitCubeSubspace

/-! ### Non-vacuity and sharpness witnesses on `Fin 1` -/

section Witnesses

private lemma forall_eval_nonneg_of_isKSosMod_one_span_deg3 {p : MvPolynomial (Fin 1) ℝ}
    (hp_deg :
      (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℝ)) p).natDegree = 3)
    (hp_mon : (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℝ)) p).Monic)
    {f : MvPolynomial (Fin 1) ℝ} (hf : f.totalDegree ≤ 1)
    (hmod : IsKSosMod 1 (Ideal.span {p}) f) (x : Fin 1 → ℝ) : 0 ≤ eval x f := by
  let φ : MvPolynomial (Fin 1) ℝ →ₐ[ℝ] Polynomial ℝ := MvPolynomial.aeval (fun _ ↦ Polynomial.X)
  have hdeg1 (g : MvPolynomial (Fin 1) ℝ) (hg : g.totalDegree ≤ 1) : (φ g).natDegree ≤ 1 := by
    rw [eq_linPoly_of_totalDegree_le_one hg, linPoly, Fin.sum_univ_one, map_add, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))
  obtain ⟨s, ⟨m, h, hh_deg, rfl⟩, hmem⟩ := hmod
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
  have hq0 : φ q = 0 := by
    by_contra hq_ne
    have hdeg_rhs : (φ p * φ q).natDegree ≥ 3 := by
      rw [hp_mon.natDegree_mul' hq_ne, hp_deg]; omega
    have hdeg_s : (φ (∑ j : Fin m, h j ^ 2)).natDegree ≤ 2 := by
      rw [map_sum]; refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
      rw [map_pow, pow_two]
      exact Polynomial.natDegree_mul_le.trans (by linarith [hdeg1 (h j) (hh_deg j)])
    have hdeg_lhs : (φ f - φ (∑ j : Fin m, h j ^ 2)).natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le ((hdeg1 f hf).trans (by norm_num)) hdeg_s)
    have hcon := congrArg (fun u ↦ (φ u).natDegree) hq; rw [map_sub, map_mul] at hcon; omega
  have hfeq : φ f = φ (∑ j : Fin m, h j ^ 2) := by
    have hcon := congrArg φ hq
    rw [map_sub, map_mul, hq0, mul_zero, sub_eq_zero] at hcon; exact hcon
  have heval_eq (g : MvPolynomial (Fin 1) ℝ) : eval x g = Polynomial.eval (x 0) (φ g) := by
    let ev : Polynomial ℝ →ₐ[ℝ] ℝ := Polynomial.aeval (x 0)
    have hcomp : ev.comp φ = MvPolynomial.aeval x :=
      MvPolynomial.algHom_ext fun i ↦ by simp [ev, φ, Subsingleton.elim i 0]
    simpa [ev, AlgHom.comp_apply, MvPolynomial.aeval_eq_eval] using
      congrArg (fun ψ ↦ ψ g) hcomp.symm
  rw [heval_eq f, hfeq, map_sum, ← Polynomial.coe_evalRingHom, map_sum]
  exact Finset.sum_nonneg fun j _ ↦ by
    rw [Polynomial.coe_evalRingHom, map_pow, Polynomial.eval_pow]; exact sq_nonneg _

private lemma convexHull_zeroLocus_X_sq_sub_X_eq :
    convexHull ℝ (MvPolynomial.zeroLocus ℝ
      (Ideal.span ({X 0 ^ 2 - X 0} : Set (MvPolynomial (Fin 1) ℝ)))) =
        {x : Fin 1 → ℝ | ∀ i : Fin 1, 0 ≤ x i ∧ x i ≤ 1} := by
  let V := MvPolynomial.zeroLocus ℝ (Ideal.span ({X 0 ^ 2 - X 0} : Set (MvPolynomial (Fin 1) ℝ)))
  refine Subset.antisymm (convexHull_min (fun v hv i ↦ by
    rw [Subsingleton.elim i 0]
    have h0 := (MvPolynomial.mem_zeroLocus_iff.mp hv) (X 0 ^ 2 - X 0) (Ideal.subset_span rfl)
    simp only [map_sub, map_pow, MvPolynomial.aeval_X] at h0
    rcases mul_eq_zero.mp (by linear_combination h0 : v 0 * (v 0 - 1) = 0) with h | h <;>
      [rw [h]; rw [sub_eq_zero.mp h]] <;> norm_num) (fun x hx y hy a b ha hb _ i ↦
    ⟨add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hy i).1),
     by change a * x i + b * y i ≤ 1; nlinarith [(hx i).2, (hy i).2]⟩)) fun x hx ↦ ?_
  have h0V : (0 : Fin 1 → ℝ) ∈ V := fun p hp ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp
  have h1V : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ V := fun p hp ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp
  rw [show x = (1 - x 0) • (0 : Fin 1 → ℝ) + x 0 • (fun _ ↦ 1) by
    ext i; rw [Subsingleton.elim i 0]; simp]
  exact convex_convexHull ℝ V (subset_convexHull ℝ V h0V) (subset_convexHull ℝ V h1V)
    (sub_nonneg.mpr (hx 0).2) (hx 0).1 (by ring)

private lemma convexHull_zeroLocus_X_mul_sub_one_two_subset :
    convexHull ℝ (MvPolynomial.zeroLocus ℝ
      (Ideal.span ({X 0 * (X 0 - 1) * (X 0 - 2)} : Set (MvPolynomial (Fin 1) ℝ)))) ⊆
        {x : Fin 1 → ℝ | x 0 ≤ 2} :=
  convexHull_min (fun v hv ↦ by
    change v 0 ≤ 2; have h0 := (MvPolynomial.mem_zeroLocus_iff.mp hv) _ (Ideal.subset_span rfl)
    simp only [map_mul, map_sub, map_one, MvPolynomial.aeval_X, map_ofNat] at h0
    rcases mul_eq_zero.mp h0 with h12 | h2 <;>
      [rcases mul_eq_zero.mp h12 with h0' | h1' <;> linarith; linarith])
    (fun (x : Fin 1 → ℝ) hx (y : Fin 1 → ℝ) hy a b ha hb _ ↦ by
      change a * x 0 + b * y 0 ≤ 2; change x 0 ≤ 2 at hx; change y 0 ≤ 2 at hy; nlinarith)

private lemma zeroLocus_X_cube_eq :
    MvPolynomial.zeroLocus ℝ (Ideal.span ({X 0 ^ 3} : Set (MvPolynomial (Fin 1) ℝ))) = {0} := by
  ext x; simp only [MvPolynomial.mem_zeroLocus_iff, Ideal.mem_span_singleton, mem_singleton_iff]
  exact ⟨fun h ↦ funext fun i ↦ by
    rw [Subsingleton.elim i 0]; simpa [map_pow, MvPolynomial.aeval_X] using h (X 0 ^ 3) dvd_rfl,
    fun h p ⟨q, hq⟩ ↦ by subst h; simp [hq]⟩

/-- Positive witness: `⟨X 0 ^ 2 - X 0⟩` on `Fin 1` has a 2-level real variety `{0, 1}`. -/
theorem isTwoLevel_zeroLocus_X_sq_sub_X :
    IsTwoLevel (MvPolynomial.zeroLocus ℝ
      (Ideal.span ({X 0 ^ 2 - X 0} : Set (MvPolynomial (Fin 1) ℝ)))) :=
  isTwoLevel_of_eq_affineSubspace_inter_unitCube (fun v hv i ↦ by
    rw [Subsingleton.elim i 0]
    have h0 := (MvPolynomial.mem_zeroLocus_iff.mp hv) (X 0 ^ 2 - X 0) (Ideal.subset_span rfl)
    simp only [map_sub, map_pow, MvPolynomial.aeval_X] at h0
    rcases mul_eq_zero.mp (by linear_combination h0 : v 0 * (v 0 - 1) = 0) with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)) ⟨⊤, by simpa using convexHull_zeroLocus_X_sq_sub_X_eq⟩

/-- Positive witness: `⟨X 0 ^ 2 - X 0⟩` on `Fin 1` is `TH_1`-exact. -/
theorem isThetaExact_one_X_sq_sub_X :
    IsThetaExact 1 (Ideal.span ({X 0 ^ 2 - X 0} : Set (MvPolynomial (Fin 1) ℝ))) := by
  let I : Ideal (MvPolynomial (Fin 1) ℝ) := Ideal.span {X 0 ^ 2 - X 0}
  refine Subset.antisymm (fun x hx ↦ ?_) (closure_convexHull_zeroLocus_subset_thetaBody 1 I)
  have h1X_deg : (1 - X 0 : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 1 :=
    (totalDegree_sub_le' _ _).trans (max_le (by simp) (totalDegree_X 0).le)
  have h0 : 0 ≤ x 0 := by simpa using (hx (X 0) (totalDegree_X 0).le
    ⟨X 0 ^ 2, isBoundedDegreeSOS_sq (totalDegree_X 0).le,
      Ideal.mem_span_singleton.mpr ⟨-1, by ring⟩⟩)
  have h1 : x 0 ≤ 1 := by
    have := hx (1 - X 0) h1X_deg ⟨(1 - X 0) ^ 2, isBoundedDegreeSOS_sq h1X_deg,
      Ideal.mem_span_singleton.mpr ⟨-1, by ring⟩⟩
    simp only [map_sub, map_one, eval_X] at this; linarith
  exact subset_closure (convexHull_zeroLocus_X_sq_sub_X_eq ▸ fun i ↦
    by rw [Subsingleton.elim i 0]; exact ⟨h0, h1⟩)

/-- Negative witness: `{0, 1, 2}` on `Fin 1` is not 2-level. -/
theorem not_isTwoLevel_zeroLocus_X_mul_sub_one_two :
    ¬ IsTwoLevel (MvPolynomial.zeroLocus ℝ
      (Ideal.span ({X 0 * (X 0 - 1) * (X 0 - 2)} : Set (MvPolynomial (Fin 1) ℝ)))) := by
  let I : Ideal (MvPolynomial (Fin 1) ℝ) := Ideal.span {X 0 * (X 0 - 1) * (X 0 - 2)}
  rintro ⟨m, g, hdeg, hconv, htwo⟩
  have hmem (c : ℝ) (hc : c = 0 ∨ c = 1 ∨ c = 2) :
      (fun _ : Fin 1 ↦ c) ∈ MvPolynomial.zeroLocus ℝ I := by
    rw [MvPolynomial.mem_zeroLocus_iff]
    rintro p hp; obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    simp only [map_mul, map_sub, map_one, MvPolynomial.aeval_X, map_ofNat]
    rcases hc with rfl | rfl | rfl <;> ring
  have hnot : (fun _ : Fin 1 ↦ (3 : ℝ)) ∉ convexHull ℝ (MvPolynomial.zeroLocus ℝ I) := fun h3 ↦
    by linarith [show (3 : ℝ) ≤ 2 from convexHull_zeroLocus_X_mul_sub_one_two_subset h3]
  rw [hconv] at hnot; simp only [mem_ofPred_eq, not_forall, not_le] at hnot
  obtain ⟨j, hj⟩ := hnot; obtain ⟨α, hα⟩ := htwo j
  set b := (g j).coeff 0; set c := (g j).coeff (Finsupp.single 0 1)
  have hev (t : ℝ) : eval (fun _ : Fin 1 ↦ t) (g j) = b + c * t := by
    conv_lhs => rw [eq_linPoly_of_totalDegree_le_one (hdeg j)]
    simp [eval_linPoly, polyCoords, dotProduct]; rfl
  have hv0 : 0 ≤ b + c * 0 := hev 0 ▸ (hconv ▸ subset_convexHull ℝ _ (hmem 0 (Or.inl rfl))) j
  have hv2 : 0 ≤ b + c * 2 :=
    hev 2 ▸ (hconv ▸ subset_convexHull ℝ _ (hmem 2 (Or.inr (Or.inr rfl)))) j
  have hv3 : b + c * 3 < 0 := hev 3 ▸ hj
  have h0 := hα (fun _ ↦ 0) (hmem 0 (Or.inl rfl))
  have h1 := hα (fun _ ↦ 1) (hmem 1 (Or.inr (Or.inl rfl)))
  have h2 := hα (fun _ ↦ 2) (hmem 2 (Or.inr (Or.inr rfl)))
  rw [hev 0] at h0; rw [hev 1] at h1; rw [hev 2] at h2
  rcases h0 with h00 | h0a <;> rcases h1 with h10 | h1a <;> rcases h2 with h20 | h2a <;> linarith

/-- Negative witness: `⟨X 0 * (X 0 - 1) * (X 0 - 2)⟩` on `Fin 1` is not `TH_1`-exact. -/
theorem not_isThetaExact_one_X_mul_sub_one_two :
    ¬ IsThetaExact 1
      (Ideal.span ({X 0 * (X 0 - 1) * (X 0 - 2)} : Set (MvPolynomial (Fin 1) ℝ))) := by
  let p : MvPolynomial (Fin 1) ℝ := X 0 * (X 0 - 1) * (X 0 - 2)
  let I : Ideal (MvPolynomial (Fin 1) ℝ) := Ideal.span {p}
  let φp : Polynomial ℝ := MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℝ)) p
  have hp_eq : φp = Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) := by
    simp [φp, p, map_mul, map_sub]
  have h1C : (1 : Polynomial ℝ) = Polynomial.C 1 := by simp
  have h2C : (2 : Polynomial ℝ) = Polynomial.C 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Polynomial.C_eq_natCast, Nat.cast_ofNat]
  have hp_mon : φp.Monic := by
    rw [hp_eq, h1C, h2C]
    exact (Polynomial.monic_X.mul (Polynomial.monic_X_sub_C 1)).mul (Polynomial.monic_X_sub_C 2)
  have hp_deg : φp.natDegree = 3 := by
    rw [hp_eq, h1C, h2C, (Polynomial.monic_X.mul (Polynomial.monic_X_sub_C 1)).natDegree_mul'
        (Polynomial.monic_X_sub_C 2).ne_zero, Polynomial.monic_X.natDegree_mul'
        (Polynomial.monic_X_sub_C 1).ne_zero, Polynomial.natDegree_X,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  intro hExact
  have h3theta : (fun _ : Fin 1 ↦ (3 : ℝ)) ∈ thetaBody 1 I := fun _ hf hmod ↦
    forall_eval_nonneg_of_isKSosMod_one_span_deg3 hp_deg hp_mon hf hmod _
  rw [isThetaExact_iff.mp hExact] at h3theta
  have hsub := closure_minimal convexHull_zeroLocus_X_mul_sub_one_two_subset
    (isClosed_le (continuous_apply 0) continuous_const)
  linarith [show (3 : ℝ) ≤ 2 from hsub h3theta]

/-- Sharpness witness: the real variety of the non-real ideal `⟨X 0 ^ 3⟩` is a singleton, hence
2-level. -/
theorem isTwoLevel_zeroLocus_X_cube :
    IsTwoLevel (MvPolynomial.zeroLocus ℝ
      (Ideal.span ({X 0 ^ 3} : Set (MvPolynomial (Fin 1) ℝ)))) :=
  zeroLocus_X_cube_eq ▸ isTwoLevel_singleton 0

/-- Sharpness witness: `⟨X 0 ^ 3⟩` on `Fin 1` is not `TH_1`-exact (showing `I.IsReal` cannot
be omitted from `isThetaExact_one_iff_isTwoLevel`). -/
theorem not_isThetaExact_one_X_cube :
    ¬ IsThetaExact 1 (Ideal.span ({X 0 ^ 3} : Set (MvPolynomial (Fin 1) ℝ))) := by
  let p : MvPolynomial (Fin 1) ℝ := X 0 ^ 3
  let I : Ideal (MvPolynomial (Fin 1) ℝ) := Ideal.span {p}
  have hp_eq :
      MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℝ)) p = Polynomial.X ^ 3 := by
    simp [p]
  intro hExact
  have h1theta : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ thetaBody 1 I := fun _ hf hmod ↦
    forall_eval_nonneg_of_isKSosMod_one_span_deg3
      (by rw [hp_eq, Polynomial.natDegree_X_pow]) (hp_eq ▸ Polynomial.monic_X_pow 3) hf hmod _
  rw [isThetaExact_iff.mp hExact, zeroLocus_X_cube_eq, convexHull_singleton, closure_singleton,
    mem_singleton_iff] at h1theta
  simpa using congrFun h1theta 0

end Witnesses

end Optimization.SumOfSquares
