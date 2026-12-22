module

public import PaperLib.Combinatorics.LatticePolytope.ConeOver
public import PaperLib.Combinatorics.LatticePolytope.SimplicialEhrhart
public import PaperLib.Combinatorics.LatticePolytope.SymmetricIDP
public import PaperLib.Combinatorics.MatroidHodge.LogConcave
public import PaperLib.Order.Monotone.UnimodalSequence

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer Decomposition Property, Very Ampleness, and Unimodality of $h^*$-Vectors

This module develops textbook Ehrhart theory for the integer decomposition property (IDP), very
ampleness, unimodality and log-concavity of $h^*$-vectors, alternating binomial coefficient
identities, and the open IDP unimodality conjecture over `LatticePolytope` carriers in
$\mathbb{R}^\iota$, factored onto `LatticePolytope.IsIDP` and `LatticePolytope.HasIntegerDecompAt`:

1. **Integer decomposition property and very ampleness**: cone-height characterization
   `hasIntegerDecompAt_iff_cone`, `HasIDP` (lattice polytopes satisfying `IsIDP`, equivalently
   `HasIntegerDecompAt P k` for all $k \ge 2$, $k \ge 1$, or all $k$), and `IsVeryAmple` (all
   $k \ge N$ for some $N \ge 1$), together with closure under Cartesian products
   (`HasIDP.prodPolytope`, `IsVeryAmple.prodPolytope`), non-IDP product inheritance
   (`not_hasIDP_prodPolytope_left`, `not_hasIDP_prodPolytope_right`), coordinate reindexing, and
   unimodular affine equivalences.
2. **Ehrhart polynomials, binomial expansions, and $h^*$-vector properties**: uniqueness of the
   Ehrhart polynomial (`ehrhartPoly_unique`), invariance of `hStarPoly` under coordinate reindexing
   and unimodular affine equivalences, the alternating binomial expansion
   `coeff_hStarPoly_eq_sum_choose` and its inverse `ehrCount_eq_sum_hStarPoly_coeff_choose` /
   `hStarPoly_eq_of_ehrCount_eq_sum_choose`, cardinality of `Finset.Nat.antidiagonalTuple`,
   unimodality (`HasUnimodalHStar`) and log-concavity (`HasLogConcaveHStar`) via
   `IsUnimodalFin` and `IsLogConcaveFin`, and unimodality of nonnegative internal-zero-free
   log-concave $h^*$-vectors (`HasLogConcaveHStar.hasUnimodalHStar`).
3. **Open IDP unimodality conjecture and concrete witnesses**: `IDPUnimodalityConjecture` (Schepers–
   Van Langenhoven / Ferroni–Higashitani) with its universe-polymorphic equivalence
   `idpUnimodalityConjecture_iff_forall_finite`, positive witnesses on $[0, 1]^2$ and $\{0\}$, and a
   negative witness on the $3$-dimensional parity simplex $\mathrm{conv}\{(0,0,0), (1,1,0),
   (1,0,1), (0,1,1)\}$ (`evenSumTetrahedron`) failing both `IsVeryAmple` and `HasIDP`.

## Main declarations

- `LatticePolytope.HasIDP`, `LatticePolytope.hasIDP_iff_isIDP`, `LatticePolytope.HasIDP.isIDP`,
  `LatticePolytope.IsVeryAmple`, `LatticePolytope.hasIntegerDecompAt_iff_cone`.
- `LatticePolytope.IsLatticePolytope.prodPolytope`, `LatticePolytope.HasIDP.prodPolytope`,
  `LatticePolytope.IsVeryAmple.prodPolytope`, `LatticePolytope.not_hasIDP_prodPolytope_left`,
  `LatticePolytope.not_hasIDP_prodPolytope_right`, `LatticePolytope.HasIDP.image_affineEquiv`,
  `LatticePolytope.IsVeryAmple.image_affineEquiv`.
- `LatticePolytope.ehrhartPoly_unique`, `LatticePolytope.hStarPoly_reindexPolytope`,
  `LatticePolytope.hStarPoly_image_affineEquiv`, `LatticePolytope.coeff_hStarPoly_eq_sum_choose`,
  `LatticePolytope.ehrCount_eq_sum_hStarPoly_coeff_choose`,
  `LatticePolytope.hStarPoly_eq_of_ehrCount_eq_sum_choose`,
  `LatticePolytope.card_antidiagonalTuple_succ`.
- `LatticePolytope.hStarVec`, `LatticePolytope.HasUnimodalHStar`,
  `LatticePolytope.HasLogConcaveHStar`, `LatticePolytope.HasLogConcaveHStar.hasUnimodalHStar`.
- `LatticePolytope.IDPUnimodalityConjecture`,
  `LatticePolytope.idpUnimodalityConjecture_iff_forall_finite`.
- `LatticePolytope.unitSquare2D_hasIDP`, `LatticePolytope.unitSquare2D_isVeryAmple`,
  `LatticePolytope.unitSquare2D_hasUnimodalHStar`,
  `LatticePolytope.paritySimplex3D_not_isVeryAmple`.

## References

* Johannes Hofscheier, Vadym Kurylenko, Benjamin Nill, *A very ample lattice polytope with a
  non-unimodal $h^*$-vector*, arXiv:2608.21507 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Pointwise Polynomial

namespace LatticePolytope

/-! ### 1. Integer decomposition property and very ampleness -/

section IntegerDecomposition

/-- Cone-height reformulation of `HasIntegerDecompAt`: a lattice point $(z, k)$ at height $k$
over $kP$ is a sum of $k$ height-$1$ cone vectors $(f_j, 1)$ with $f_j \in P \cap \mathbb{Z}^\iota$.
-/
theorem hasIntegerDecompAt_iff_cone {ι : Type*} {P : Set (ι → ℝ)} {k : ℕ} :
    HasIntegerDecompAt P k ↔
      ∀ z ∈ latticeSet P k, ∃ f : Fin k → (ι → ℤ),
        (∀ j : Fin k, f j ∈ latticeSet P 1) ∧
          (∑ j : Fin k, simplexConeVec (f j)) = Option.elim' (k : ℤ) z := by
  rw [hasIntegerDecompAt_iff]
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · obtain ⟨f, hfmem, hfsum⟩ := h z hz
    refine ⟨f, hfmem, funext fun o ↦ ?_⟩
    cases o with
    | none => simp [simplexConeVec_none]
    | some i => simpa [simplexConeVec_some] using congrFun hfsum i
  · obtain ⟨f, hfmem, hfsum⟩ := h z hz
    exact ⟨f, hfmem, funext fun i ↦ by simpa [simplexConeVec_some] using congrFun hfsum (some i)⟩

/-- A subset $P \subseteq \mathbb{R}^\iota$ has the **Integer Decomposition Property** (IDP) if it
is a lattice polytope and satisfies `LatticePolytope.IsIDP P` (equivalently,
`HasIntegerDecompAt P k` for every $k \ge 2$). -/
def HasIDP {ι : Type*} (P : Set (ι → ℝ)) : Prop :=
  IsLatticePolytope P ∧ IsIDP P

/-- Definitional characterization of `LatticePolytope.HasIDP`. -/
theorem hasIDP_def {ι : Type*} (P : Set (ι → ℝ)) :
    HasIDP P = (IsLatticePolytope P ∧ ∀ k : ℕ, 2 ≤ k → HasIntegerDecompAt P k) :=
  propext
    ⟨fun ⟨hL, hI⟩ ↦ ⟨hL, (isIDP_iff_two_le_hasIntegerDecompAt hL.convex).mp hI⟩,
     fun ⟨hL, h2⟩ ↦ ⟨hL, (isIDP_iff_two_le_hasIntegerDecompAt hL.convex).mpr h2⟩⟩

@[simp, grind =] lemma hasIDP_iff {ι : Type*} {P : Set (ι → ℝ)} :
    HasIDP P ↔ IsLatticePolytope P ∧ ∀ k : ℕ, 2 ≤ k → HasIntegerDecompAt P k :=
  iff_of_eq (hasIDP_def P)

/-- Equivalence characterization of `HasIDP` in terms of `LatticePolytope.IsIDP`. -/
theorem hasIDP_iff_isIDP {ι : Type*} {P : Set (ι → ℝ)} :
    HasIDP P ↔ IsLatticePolytope P ∧ IsIDP P := Iff.rfl

/-- Extracting `LatticePolytope.IsIDP` from `HasIDP`. -/
theorem HasIDP.isIDP {ι : Type*} {P : Set (ι → ℝ)} (hP : HasIDP P) : IsIDP P := hP.2

/-- `HasIDP` is equivalent to `IsLatticePolytope P` together with `HasIntegerDecompAt P k` for
all $k \ge 1$. -/
theorem hasIDP_iff_one_le {ι : Type*} {P : Set (ι → ℝ)} :
    HasIDP P ↔ IsLatticePolytope P ∧ ∀ k : ℕ, 1 ≤ k → HasIntegerDecompAt P k := by
  rw [hasIDP_iff]
  refine ⟨fun ⟨hL, h2⟩ ↦ ⟨hL, fun k hk ↦ ?_⟩,
    fun ⟨hL, h1⟩ ↦ ⟨hL, fun k hk ↦ h1 k (by omega)⟩⟩
  rcases eq_or_lt_of_le hk with rfl | hgt
  · exact hasIntegerDecompAt_one P
  · exact h2 k hgt

/-- `HasIDP` is equivalent to `IsLatticePolytope P` together with `HasIntegerDecompAt P k` for
all $k \in \mathbb{N}$. -/
theorem hasIDP_iff_forall {ι : Type*} {P : Set (ι → ℝ)} :
    HasIDP P ↔ IsLatticePolytope P ∧ ∀ k : ℕ, HasIntegerDecompAt P k := by
  rw [hasIDP_iff_one_le]
  refine ⟨fun ⟨hL, h1⟩ ↦ ⟨hL, fun k ↦ ?_⟩, fun ⟨hL, h0⟩ ↦ ⟨hL, fun k _ ↦ h0 k⟩⟩
  cases k with
  | zero => exact hasIntegerDecompAt_zero P
  | succ k => exact h1 (k + 1) (Nat.succ_pos k)

/-- Extracting `IsLatticePolytope` from `HasIDP`. -/
theorem HasIDP.isLatticePolytope {ι : Type*} {P : Set (ι → ℝ)} (hP : HasIDP P) :
    IsLatticePolytope P := hP.1

/-- Extracting `HasIntegerDecompAt` from `HasIDP`. -/
theorem HasIDP.hasIntegerDecompAt {ι : Type*} {P : Set (ι → ℝ)} (hP : HasIDP P) (k : ℕ) :
    HasIntegerDecompAt P k :=
  hP.2.hasIntegerDecompAt hP.1.convex k

/-- A subset $P \subseteq \mathbb{R}^\iota$ is **very ample** if it is a lattice polytope and there
exists a positive integer $N \ge 1$ such that `HasIntegerDecompAt P k` holds for all $k \ge N$. -/
def IsVeryAmple {ι : Type*} (P : Set (ι → ℝ)) : Prop :=
  IsLatticePolytope P ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ k : ℕ, N ≤ k → HasIntegerDecompAt P k

/-- Definitional characterization of `LatticePolytope.IsVeryAmple`. -/
theorem isVeryAmple_def {ι : Type*} (P : Set (ι → ℝ)) :
    IsVeryAmple P =
      (IsLatticePolytope P ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ k : ℕ, N ≤ k → HasIntegerDecompAt P k) := by rfl

@[simp, grind =] lemma isVeryAmple_iff {ι : Type*} {P : Set (ι → ℝ)} :
    IsVeryAmple P ↔
      IsLatticePolytope P ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ k : ℕ, N ≤ k → HasIntegerDecompAt P k := Iff.rfl

/-- Extracting `IsLatticePolytope` from `IsVeryAmple`. -/
theorem IsVeryAmple.isLatticePolytope {ι : Type*} {P : Set (ι → ℝ)} (hP : IsVeryAmple P) :
    IsLatticePolytope P := hP.1

/-- Every IDP lattice polytope is very ample (with threshold $N = 2$). -/
theorem HasIDP.isVeryAmple {ι : Type*} {P : Set (ι → ℝ)} (hP : HasIDP P) : IsVeryAmple P :=
  ⟨hP.1, 2, by omega, (hasIDP_iff.mp hP).2⟩

end IntegerDecomposition

/-! ### 2. Closure under Cartesian products, reindexing, and unimodular equivalences -/

section Invariance

/-- Cartesian products preserve `IsLatticePolytope`. -/
theorem IsLatticePolytope.prodPolytope {ι κ : Type*} {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hP : IsLatticePolytope P) (hQ : IsLatticePolytope Q) :
    IsLatticePolytope (prodPolytope P Q) := by
  classical
  rcases hP with ⟨S, rfl⟩
  rcases hQ with ⟨T, rfl⟩
  refine ⟨(S ×ˢ T).image (fun p ↦ Sum.elim p.1 p.2), ?_⟩
  rw [prodPolytope_convexHull]
  congr 1
  ext x
  simp only [mem_prodPolytope, Set.mem_image, Finset.mem_coe, Finset.mem_product,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨a, ha, haeq⟩, ⟨b, hb, hbeq⟩⟩
    refine ⟨Sum.elim a b, ⟨(a, b), ⟨ha, hb⟩, rfl⟩, funext fun t ↦ ?_⟩
    cases t with
    | inl i => simpa [intCast_apply] using congrFun haeq i
    | inr j => simpa [intCast_apply] using congrFun hbeq j
  · rintro ⟨_, ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩, rfl⟩
    refine ⟨⟨a, ha, funext fun i ↦ rfl⟩, ⟨b, hb, funext fun j ↦ rfl⟩⟩

/-- Coordinate reindexing preserves `IsLatticePolytope`. -/
theorem IsLatticePolytope.reindexPolytope {ι κ : Type*} (e : ι ≃ κ) {P : Set (ι → ℝ)}
    (hP : IsLatticePolytope P) :
    IsLatticePolytope (LatticePolytope.reindexPolytope e P) := by
  let f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ) := (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toAffineEquiv
  have hf_app : ∀ x : ι → ℝ, f x = x ∘ e.symm := fun _ ↦ rfl
  have hf_symm : ∀ y : κ → ℝ, f.symm y = y ∘ e := fun y ↦
    f.symm_apply_eq.mpr (funext fun k ↦ by simp [hf_app, Function.comp_def])
  have hf : IsUnimodularAffineEquiv f := by
    refine ⟨fun z ↦ ⟨z ∘ e.symm, funext fun k ↦ by simp [hf_app, intCast_apply]⟩,
      fun w ↦ ⟨w ∘ e, funext fun i ↦ by simp [hf_symm, intCast_apply]⟩⟩
  have himg : LatticePolytope.reindexPolytope e P = f '' P := by
    ext y
    exact ⟨fun hy ↦ ⟨y ∘ e, hy, funext fun k ↦ by simp [hf_app]⟩,
      fun ⟨_, hx, h⟩ ↦ h ▸ by simpa [mem_reindexPolytope, hf_app, Function.comp_def] using hx⟩
  rw [himg]
  exact hP.image_affineEquiv hf

/-- Cartesian products preserve `HasIDP`. -/
theorem HasIDP.prodPolytope {ι κ : Type*} {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hP : HasIDP P) (hQ : HasIDP Q) : HasIDP (LatticePolytope.prodPolytope P Q) :=
  ⟨hP.1.prodPolytope hQ.1, hP.2.prodPolytope hP.1.convex hQ.1.convex hQ.2⟩

/-- If $Q$ is a lattice polytope with at least one lattice point and $P$ is a lattice polytope that
is not IDP, then $P \times Q$ is not IDP. -/
theorem not_hasIDP_prodPolytope_left {ι κ : Type*} {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hQne : (latticeSet Q 1).Nonempty) (hPlat : IsLatticePolytope P) (hNot : ¬ HasIDP P) :
    ¬ HasIDP (prodPolytope P Q) := by
  intro hPQ
  exact hNot (hasIDP_iff.mpr
    ⟨hPlat, fun k _ ↦ (hPQ.hasIntegerDecompAt k).of_prodPolytope_left hQne⟩)

/-- If $P$ is a lattice polytope with at least one lattice point and $Q$ is a lattice polytope that
is not IDP, then $P \times Q$ is not IDP. -/
theorem not_hasIDP_prodPolytope_right {ι κ : Type*} {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hPne : (latticeSet P 1).Nonempty) (hQlat : IsLatticePolytope Q) (hNot : ¬ HasIDP Q) :
    ¬ HasIDP (prodPolytope P Q) := by
  intro hPQ
  exact hNot (hasIDP_iff.mpr
    ⟨hQlat, fun k _ ↦ (hPQ.hasIntegerDecompAt k).of_prodPolytope_right hPne⟩)

/-- Cartesian products preserve `IsVeryAmple`. -/
theorem IsVeryAmple.prodPolytope {ι κ : Type*} {P : Set (ι → ℝ)} {Q : Set (κ → ℝ)}
    (hP : IsVeryAmple P) (hQ : IsVeryAmple Q) :
    IsVeryAmple (LatticePolytope.prodPolytope P Q) := by
  rcases hP with ⟨hPlat, N₁, hN₁, hP⟩
  rcases hQ with ⟨hQlat, N₂, hN₂, hQ⟩
  refine ⟨hPlat.prodPolytope hQlat, max N₁ N₂, le_max_of_le_left hN₁, fun k hk ↦ ?_⟩
  exact (hP k ((le_max_left N₁ N₂).trans hk)).prodPolytope
    (hQ k ((le_max_right N₁ N₂).trans hk))

/-- Coordinate reindexing preserves `HasIDP`. -/
theorem HasIDP.reindexPolytope {ι κ : Type*} (e : ι ≃ κ) {P : Set (ι → ℝ)} (hP : HasIDP P) :
    HasIDP (LatticePolytope.reindexPolytope e P) :=
  ⟨hP.1.reindexPolytope e, hP.2.reindexPolytope e⟩

/-- Coordinate reindexing equivalence for `HasIDP`. -/
theorem hasIDP_reindexPolytope_iff {ι κ : Type*} (e : ι ≃ κ) {P : Set (ι → ℝ)} :
    HasIDP (reindexPolytope e P) ↔ HasIDP P := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.reindexPolytope e⟩
  have hback : reindexPolytope e.symm (reindexPolytope e P) = P := by
    ext x; simp [mem_reindexPolytope, Function.comp_def]
  simpa [hback] using h.reindexPolytope e.symm

/-- Coordinate reindexing preserves `IsVeryAmple`. -/
theorem IsVeryAmple.reindexPolytope {ι κ : Type*} (e : ι ≃ κ) {P : Set (ι → ℝ)}
    (hP : IsVeryAmple P) : IsVeryAmple (LatticePolytope.reindexPolytope e P) := by
  rcases hP with ⟨hPlat, N, hN, hP⟩
  exact ⟨hPlat.reindexPolytope e, N, hN,
    fun k hk ↦ (hasIntegerDecompAt_reindexPolytope_iff e P k).mpr (hP k hk)⟩

/-- Unimodular affine equivalences preserve `HasIDP`. -/
theorem HasIDP.image_affineEquiv {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) {P : Set (ι → ℝ)} (hP : HasIDP P) : HasIDP (f '' P) :=
  ⟨hP.1.image_affineEquiv hf, hP.2.image_affineEquiv hf⟩

/-- Unimodular affine equivalences preserve `IsVeryAmple`. -/
theorem IsVeryAmple.image_affineEquiv {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) {P : Set (ι → ℝ)} (hP : IsVeryAmple P) :
    IsVeryAmple (f '' P) := by
  rcases hP with ⟨hPlat, N, hN, hP⟩
  exact ⟨hPlat.image_affineEquiv hf, N, hN, fun k hk ↦ (hP k hk).image_affineEquiv hf⟩

end Invariance

/-! ### 3. Ehrhart uniqueness, binomial identities, and $h^*$-vector unimodality -/

section EhrhartAndHStar

/-- **Uniqueness of the Ehrhart polynomial**: two real polynomials agreeing on all positive
integers $k \ge 1$ (in particular, agreeing with `ehrCount P k`) are identical. -/
private theorem ehrhartPoly_unique {p q : ℝ[X]}
    (heq : ∀ k : ℕ, 1 ≤ k → p.eval (k : ℝ) = q.eval (k : ℝ)) : p = q := by
  rw [← sub_eq_zero]
  refine Polynomial.eq_zero_of_infinite_isRoot (p - q) ?_
  have hsub : Set.Infinite (Set.range (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ))) :=
    Set.infinite_range_of_injective fun a b hab ↦ by
      have h' : ((a + 1 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) := hab
      exact Nat.succ.inj (Nat.cast_injective h')
  refine hsub.mono ?_
  rintro _ ⟨k, rfl⟩
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
  exact heq (k + 1) (Nat.succ_pos k)

/-- Coordinate reindexing preserves `LatticePolytope.hStarPoly`. -/
private theorem hStarPoly_reindexPolytope {ι κ : Type*} (e : ι ≃ κ) (P : Set (ι → ℝ)) :
    hStarPoly (reindexPolytope e P) = hStarPoly P := by
  rw [hStarPoly_def, hStarPoly_def, affineDim_reindexPolytope, hStarPolyAt_def, hStarPolyAt_def]
  have hser : ehrhartSeries (reindexPolytope e P) = ehrhartSeries P := by
    ext q; simp [coeff_ehrhartSeries, ehrCount_reindexPolytope]
  rw [hser]

/-- Unimodular affine equivalences preserve `LatticePolytope.hStarPoly`. -/
theorem hStarPoly_image_affineEquiv {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) (P : Set (ι → ℝ)) :
    hStarPoly (f '' P) = hStarPoly P := by
  rw [hStarPoly_def, hStarPoly_def, affineDim_image_affineEquiv, hStarPolyAt_def, hStarPolyAt_def]
  have hser : ehrhartSeries (f '' P) = ehrhartSeries P := by
    ext q; simp [coeff_ehrhartSeries, ehrCount_image_affineEquiv hf]
  rw [hser]

private lemma coeff_one_sub_X_pow (n k : ℕ) :
    PowerSeries.coeff k ((1 - PowerSeries.X : PowerSeries ℝ) ^ n) =
      (-1 : ℝ) ^ k * ((n.choose k : ℕ) : ℝ) := by
  have hbin : (1 - PowerSeries.X : PowerSeries ℝ) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        PowerSeries.C (((-1 : ℝ) ^ j) * ((n.choose j : ℕ) : ℝ)) * PowerSeries.X ^ j := by
    rw [sub_eq_add_neg, add_comm (1 : PowerSeries ℝ) (-PowerSeries.X),
      (Commute.one_right (-PowerSeries.X : PowerSeries ℝ)).add_pow n]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hneg : (-PowerSeries.X : PowerSeries ℝ) ^ j =
        PowerSeries.C ((-1 : ℝ) ^ j) * PowerSeries.X ^ j := by
      rw [neg_eq_neg_one_mul, mul_pow,
        show ((-1 : PowerSeries ℝ) ^ j) = PowerSeries.C ((-1 : ℝ) ^ j) by simp]
    have hch : ((n.choose j : ℕ) : PowerSeries ℝ) = PowerSeries.C ((n.choose j : ℕ) : ℝ) := by
      simp
    rw [one_pow, mul_one, hneg, hch, mul_assoc, mul_comm (PowerSeries.X ^ j), ← mul_assoc,
      ← map_mul]
  rw [hbin, map_sum]
  by_cases hk : k < n + 1
  · rw [Finset.sum_eq_single k]
    · simp only [PowerSeries.coeff_C_mul_X_pow, ↓reduceIte]
    · intro j _ hjk
      simp only [PowerSeries.coeff_C_mul_X_pow, hjk.symm, ↓reduceIte]
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr hk) hmem
  · have hgt : n < k := by omega
    rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' : j < n + 1 := Finset.mem_range.mp hj
    simp only [PowerSeries.coeff_C_mul_X_pow, show k ≠ j by omega, ↓reduceIte]

/-- **Alternating binomial formula for $h^*$-coefficients**: whenever $P \subseteq \mathbb{R}^\iota$
has a rational Ehrhart series of dimension $d = \dim_{\mathrm{aff}}(P)$,
for every $r \in \mathbb{N}$ the $r$-th coefficient of $h^*(P; X)$ is
$\sum_{m = 0}^{r} (-1)^{r - m} \binom{d + 1}{r - m} \mathrm{ehr}_P(m)$. -/
theorem coeff_hStarPoly_eq_sum_choose {ι : Type*} {P : Set (ι → ℝ)}
    (hP : HasEhrhartRationalSeries P) (r : ℕ) :
    (hStarPoly P).coeff r =
      ∑ m ∈ Finset.range (r + 1),
        (-1 : ℝ) ^ (r - m) * (((affineDim P + 1).choose (r - m) : ℕ) : ℝ) *
          (ehrCount P m : ℝ) := by
  have hr := congrArg (PowerSeries.coeff r) hP
  rw [Polynomial.coeff_coe, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    at hr
  dsimp only at hr
  rw [← hr, ← Finset.sum_range_reflect (fun k ↦
    PowerSeries.coeff k ((1 - PowerSeries.X : PowerSeries ℝ) ^ (affineDim P + 1)) *
      PowerSeries.coeff (r - k) (ehrhartSeries P)) (r + 1)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmle : m ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  rw [show r + 1 - 1 - m = r - m by omega, Nat.sub_sub_self hmle,
    coeff_one_sub_X_pow, coeff_ehrhartSeries]

/-- Integer-valued version of `coeff_hStarPoly_eq_sum_choose`. -/
theorem coeff_hStarPoly_int_eq_sum_choose {ι : Type*} {P : Set (ι → ℝ)}
    (hP : HasEhrhartRationalSeries P) (r : ℕ) :
    (hStarPoly P).coeff r =
      ((∑ m ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ (r - m) * (((affineDim P + 1).choose (r - m) : ℕ) : ℤ) *
          (ehrCount P m : ℤ) : ℤ) : ℝ) := by
  rw [coeff_hStarPoly_eq_sum_choose hP r]
  push_cast
  rfl

/-- Inverse binomial formula recovering $\mathrm{ehr}_P(m)$ from the $h^*$-coefficients. -/
theorem ehrCount_eq_sum_hStarPoly_coeff_choose {ι : Type*} {P : Set (ι → ℝ)}
    (hP : HasEhrhartRationalSeries P) (m : ℕ) :
    (ehrCount P m : ℝ) =
      ∑ j ∈ Finset.range (affineDim P + 1),
        (hStarPoly P).coeff j * ((m + affineDim P - j).choose (affineDim P) : ℝ) := by
  set d := affineDim P
  set h := hStarPoly P
  have hmul : ehrhartSeries P =
      (h : PowerSeries ℝ) * (PowerSeries.invOneSubPow ℝ (d + 1)).val := by
    calc
      ehrhartSeries P = 1 * ehrhartSeries P := (one_mul _).symm
      _ = ((PowerSeries.invOneSubPow ℝ (d + 1)).val *
            (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1)) * ehrhartSeries P := by
          rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℝ (d + 1), Units.val_inv]
      _ = (PowerSeries.invOneSubPow ℝ (d + 1)).val *
            ((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) * ehrhartSeries P) := mul_assoc ..
      _ = (h : PowerSeries ℝ) * (PowerSeries.invOneSubPow ℝ (d + 1)).val := by rw [hP, mul_comm]
  have hcoe : (h : PowerSeries ℝ) =
      ∑ j ∈ Finset.range (d + 1), PowerSeries.C (h.coeff j) * PowerSeries.X ^ j := by
    ext k
    rw [Polynomial.coeff_coe, map_sum]
    by_cases hk : k < d + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk.symm]
      · exact fun hmem ↦ absurd (Finset.mem_range.mpr hk) hmem
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (natDegree_hStarPoly_le P) (by omega))]
      symm
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj' : j < d + 1 := Finset.mem_range.mp hj
      simp [show k ≠ j by omega]
  have hm := congrArg (PowerSeries.coeff m) hmul
  rw [coeff_ehrhartSeries, hcoe, Finset.sum_mul, map_sum] at hm
  rw [hm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs with hjm
  · rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      show d + (m - j) = m + d - j by omega]
  · simp [Nat.choose_eq_zero_of_lt (show m + d - j < d by omega)]

/-- Identifying `hStarPoly P` and establishing `HasEhrhartRationalSeries P` from a binomial-basis
formula for `ehrCount P`. -/
theorem hStarPoly_eq_of_ehrCount_eq_sum_choose {ι : Type*} {P : Set (ι → ℝ)} {h : ℝ[X]}
    (hdeg : h.natDegree ≤ affineDim P)
    (hehr : ∀ m : ℕ, (ehrCount P m : ℝ) =
      ∑ j ∈ Finset.range (affineDim P + 1),
        h.coeff j * ((m + affineDim P - j).choose (affineDim P) : ℝ)) :
    HasEhrhartRationalSeries P ∧ hStarPoly P = h := by
  set d := affineDim P
  have hcoe : (h : PowerSeries ℝ) =
      ∑ j ∈ Finset.range (d + 1), PowerSeries.C (h.coeff j) * PowerSeries.X ^ j := by
    ext k
    rw [Polynomial.coeff_coe, map_sum]
    by_cases hk : k < d + 1
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk.symm]
      · exact fun hmem ↦ absurd (Finset.mem_range.mpr hk) hmem
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))]
      symm
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj' : j < d + 1 := Finset.mem_range.mp hj
      simp [show k ≠ j by omega]
  have hmul : ehrhartSeries P =
      (h : PowerSeries ℝ) * (PowerSeries.invOneSubPow ℝ (d + 1)).val := by
    rw [hcoe, Finset.sum_mul]
    ext m
    rw [coeff_ehrhartSeries, hehr m, map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs with hjm
    · rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
        show d + (m - j) = m + d - j by omega]
    · simp [Nat.choose_eq_zero_of_lt (show m + d - j < d by omega)]
  have hser : (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) * ehrhartSeries P =
      (h : PowerSeries ℝ) := by
    rw [hmul, ← mul_assoc, mul_comm ((1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1)), mul_assoc,
      ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℝ (d + 1), Units.inv_val, mul_one]
  exact ⟨hasEhrhartRationalSeries_of_one_sub_X_pow_mul_ehrhartSeries rfl hdeg hser,
    hStarPoly_eq_of_one_sub_X_pow_mul_ehrhartSeries rfl hdeg hser⟩

/-- Cardinality of `Finset.Nat.antidiagonalTuple (d + 1) m` equals $\binom{m + d}{d}$. -/
theorem card_antidiagonalTuple_succ (d m : ℕ) :
    (Finset.Nat.antidiagonalTuple (d + 1) m).card = (m + d).choose d := by
  have hsum :
      ∀ n m : ℕ, ∑ k ∈ Finset.range (m + 1), (k + n).choose n = (m + n + 1).choose (n + 1) :=
    fun n m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, show m + 1 + n + 1 = (m + n + 1) + 1 by omega,
          Nat.choose_succ_succ (m + n + 1) n, show m + 1 + n = m + n + 1 by omega, Nat.add_comm]
  induction d generalizing m with
  | zero => simp [Finset.Nat.antidiagonalTuple_one]
  | succ d ih =>
    let f : (Σ uv : Finset.antidiagonal m, Finset.Nat.antidiagonalTuple (d + 1) uv.val.2) ≃
        Finset.Nat.antidiagonalTuple (d + 2) m :=
      { toFun := fun ⟨⟨uv, huv⟩, ⟨t, ht⟩⟩ ↦ ⟨Fin.cons uv.1 t,
          Finset.Nat.mem_antidiagonalTuple.mpr <| by
            rw [Fin.sum_cons, Finset.Nat.mem_antidiagonalTuple.mp ht,
              Finset.mem_antidiagonal.mp huv]⟩
        invFun := fun ⟨x, hx⟩ ↦
          ⟨⟨(x 0, ∑ i : Fin (d + 1), x i.succ), Finset.mem_antidiagonal.mpr <| by
            simpa [Fin.sum_univ_succ] using Finset.Nat.mem_antidiagonalTuple.mp hx⟩,
          ⟨Fin.tail x, Finset.Nat.mem_antidiagonalTuple.mpr rfl⟩⟩
        left_inv := fun ⟨⟨⟨u, v⟩, _⟩, ⟨t, ht⟩⟩ ↦ Sigma.subtype_ext
          (Subtype.ext (Prod.ext (by simp) (by simp [Finset.Nat.mem_antidiagonalTuple.mp ht])))
          (by ext i; simp)
        right_inv := fun ⟨x, _⟩ ↦ by
          ext i
          refine Fin.cases ?_ ?_ i
          · dsimp; exact Fin.cons_zero _ _
          · intro j; dsimp; rw [Fin.cons_succ]; rfl }
    have hcard : (Finset.Nat.antidiagonalTuple (d + 2) m).card =
        ∑ uv ∈ Finset.antidiagonal m, (uv.2 + d).choose d := by
      rw [← Fintype.card_coe, ← Fintype.card_congr f, Fintype.card_sigma,
        Finset.sum_coe_sort (Finset.antidiagonal m)
          (fun uv ↦ Fintype.card (Finset.Nat.antidiagonalTuple (d + 1) uv.2))]
      refine Finset.sum_congr rfl fun uv _ ↦ ?_
      rw [Fintype.card_coe, ih uv.2]
    rw [hcard, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    dsimp only
    have hcongr : ∑ k ∈ Finset.range (m + 1), (m + 1 - 1 - k + d).choose d =
        ∑ k ∈ Finset.range m.succ, (m - k + d).choose d :=
      Finset.sum_congr rfl fun k _ ↦ by rw [show m + 1 - 1 - k = m - k by omega]
    rw [← hcongr, Finset.sum_range_reflect (fun k ↦ (k + d).choose d) (m + 1)]
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hsum d m

/-- The $h^*$-vector $(h^*_0, \dots, h^*_d)$ of $P \subseteq \mathbb{R}^\iota$ as a finite
sequence of length $d + 1$ where $d = \dim_{\mathrm{aff}}(P)$. -/
noncomputable def hStarVec {ι : Type*} (P : Set (ι → ℝ)) : Fin (affineDim P + 1) → ℝ :=
  fun i ↦ (hStarPoly P).coeff i.val

/-- Definitional characterization of `LatticePolytope.hStarVec`. -/
theorem hStarVec_def {ι : Type*} (P : Set (ι → ℝ)) :
    hStarVec P = fun i : Fin (affineDim P + 1) ↦ (hStarPoly P).coeff i.val := by rfl

@[simp, grind =] lemma hStarVec_apply {ι : Type*} (P : Set (ι → ℝ)) (i : Fin (affineDim P + 1)) :
    hStarVec P i = (hStarPoly P).coeff i.val := by rfl

/-- A subset $P \subseteq \mathbb{R}^\iota$ has a **unimodal $h^*$-vector** if
$h^*_0 \le \dots \le h^*_j \ge \dots \ge h^*_d$ for some $j \in \{0, \dots, d\}$, where
$d = \dim_{\mathrm{aff}}(P)$. -/
def HasUnimodalHStar {ι : Type*} (P : Set (ι → ℝ)) : Prop :=
  IsUnimodalFin (hStarVec P)

/-- Definitional characterization of `LatticePolytope.HasUnimodalHStar`. -/
theorem hasUnimodalHStar_def {ι : Type*} (P : Set (ι → ℝ)) :
    HasUnimodalHStar P = IsUnimodalFin (hStarVec P) := by rfl

@[simp, grind =] lemma hasUnimodalHStar_iff {ι : Type*} {P : Set (ι → ℝ)} :
    HasUnimodalHStar P ↔ IsUnimodalFin (hStarVec P) := Iff.rfl

/-- A subset $P \subseteq \mathbb{R}^\iota$ has a **log-concave $h^*$-vector** if
$h^*_{i - 1} h^*_{i + 1} \le (h^*_i)^2$ for every $1 \le i \le \deg(h^*(P)) - 1$. -/
def HasLogConcaveHStar {ι : Type*} (P : Set (ι → ℝ)) : Prop :=
  IsLogConcaveFin (fun i : Fin ((hStarPoly P).natDegree + 1) ↦ (hStarPoly P).coeff i.val)

/-- Definitional characterization of `LatticePolytope.HasLogConcaveHStar`. -/
theorem hasLogConcaveHStar_def {ι : Type*} (P : Set (ι → ℝ)) :
    HasLogConcaveHStar P =
      IsLogConcaveFin (fun i : Fin ((hStarPoly P).natDegree + 1) ↦ (hStarPoly P).coeff i.val) := by
  rfl

@[simp, grind =] lemma hasLogConcaveHStar_iff {ι : Type*} {P : Set (ι → ℝ)} :
    HasLogConcaveHStar P ↔
      IsLogConcaveFin (fun i : Fin ((hStarPoly P).natDegree + 1) ↦ (hStarPoly P).coeff i.val) :=
  Iff.rfl

/-- Coordinate reindexing preserves `HasUnimodalHStar`. -/
theorem hasUnimodalHStar_reindexPolytope_iff {ι κ : Type*} (e : ι ≃ κ) (P : Set (ι → ℝ)) :
    HasUnimodalHStar (reindexPolytope e P) ↔ HasUnimodalHStar P := by
  have hdim : affineDim (reindexPolytope e P) = affineDim P := affineDim_reindexPolytope e P
  have hpoly : hStarPoly (reindexPolytope e P) = hStarPoly P := hStarPoly_reindexPolytope e P
  simp only [hasUnimodalHStar_iff, isUnimodalFin_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨⟨k.val, hdim ▸ k.isLt⟩, ?_⟩,
    fun ⟨k, hk⟩ ↦ ⟨⟨k.val, hdim.symm ▸ k.isLt⟩, ?_⟩⟩
  · refine ⟨fun i j hij hjk ↦ ?_, fun i j hki hij ↦ ?_⟩
    · have hi' : i.val < affineDim (reindexPolytope e P) + 1 := hdim.symm ▸ i.isLt
      have hj' : j.val < affineDim (reindexPolytope e P) + 1 := hdim.symm ▸ j.isLt
      simpa [hStarVec_apply, hpoly] using
        hk.mono_left (i := ⟨i.val, hi'⟩) (j := ⟨j.val, hj'⟩)
          (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hij)) (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hjk))
    · have hi' : i.val < affineDim (reindexPolytope e P) + 1 := hdim.symm ▸ i.isLt
      have hj' : j.val < affineDim (reindexPolytope e P) + 1 := hdim.symm ▸ j.isLt
      simpa [hStarVec_apply, hpoly] using
        hk.anti_right (i := ⟨i.val, hi'⟩) (j := ⟨j.val, hj'⟩)
          (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hki)) (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hij))
  · refine ⟨fun i j hij hjk ↦ ?_, fun i j hki hij ↦ ?_⟩
    · have hi' : i.val < affineDim P + 1 := hdim ▸ i.isLt
      have hj' : j.val < affineDim P + 1 := hdim ▸ j.isLt
      simpa [hStarVec_apply, hpoly] using
        hk.mono_left (i := ⟨i.val, hi'⟩) (j := ⟨j.val, hj'⟩)
          (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hij)) (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hjk))
    · have hi' : i.val < affineDim P + 1 := hdim ▸ i.isLt
      have hj' : j.val < affineDim P + 1 := hdim ▸ j.isLt
      simpa [hStarVec_apply, hpoly] using
        hk.anti_right (i := ⟨i.val, hi'⟩) (j := ⟨j.val, hj'⟩)
          (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hki)) (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hij))

/-- Unimodular affine equivalences preserve `HasUnimodalHStar`. -/
theorem hasUnimodalHStar_image_affineEquiv_iff {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) (P : Set (ι → ℝ)) :
    HasUnimodalHStar (f '' P) ↔ HasUnimodalHStar P := by
  have hdim : affineDim (f '' P) = affineDim P := affineDim_image_affineEquiv f P
  have hpoly : hStarPoly (f '' P) = hStarPoly P := hStarPoly_image_affineEquiv hf P
  simp only [hasUnimodalHStar_iff, isUnimodalFin_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨⟨k.val, hdim ▸ k.isLt⟩, ?_⟩,
    fun ⟨k, hk⟩ ↦ ⟨⟨k.val, hdim.symm ▸ k.isLt⟩, ?_⟩⟩
  · refine ⟨fun i j hij hjk ↦ ?_, fun i j hki hij ↦ ?_⟩
    · have hi' : i.val < affineDim (f '' P) + 1 := hdim.symm ▸ i.isLt
      have hj' : j.val < affineDim (f '' P) + 1 := hdim.symm ▸ j.isLt
      simpa [hStarVec_apply, hpoly] using
        hk.mono_left (i := ⟨i.val, hi'⟩) (j := ⟨j.val, hj'⟩)
          (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hij)) (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hjk))
    · have hi' : i.val < affineDim (f '' P) + 1 := hdim.symm ▸ i.isLt
      have hj' : j.val < affineDim (f '' P) + 1 := hdim.symm ▸ j.isLt
      simpa [hStarVec_apply, hpoly] using
        hk.anti_right (i := ⟨i.val, hi'⟩) (j := ⟨j.val, hj'⟩)
          (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hki)) (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hij))
  · refine ⟨fun i j hij hjk ↦ ?_, fun i j hki hij ↦ ?_⟩
    · have hi' : i.val < affineDim P + 1 := hdim ▸ i.isLt
      have hj' : j.val < affineDim P + 1 := hdim ▸ j.isLt
      simpa [hStarVec_apply, hpoly] using
        hk.mono_left (i := ⟨i.val, hi'⟩) (j := ⟨j.val, hj'⟩)
          (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hij)) (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hjk))
    · have hi' : i.val < affineDim P + 1 := hdim ▸ i.isLt
      have hj' : j.val < affineDim P + 1 := hdim ▸ j.isLt
      simpa [hStarVec_apply, hpoly] using
        hk.anti_right (i := ⟨i.val, hi'⟩) (j := ⟨j.val, hj'⟩)
          (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hki)) (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hij))

/-- Coordinate reindexing preserves `HasLogConcaveHStar`. -/
theorem hasLogConcaveHStar_reindexPolytope_iff {ι κ : Type*} (e : ι ≃ κ) (P : Set (ι → ℝ)) :
    HasLogConcaveHStar (reindexPolytope e P) ↔ HasLogConcaveHStar P := by
  simp [hasLogConcaveHStar_iff, hStarPoly_reindexPolytope e P]

/-- Unimodular affine equivalences preserve `HasLogConcaveHStar`. -/
theorem hasLogConcaveHStar_image_affineEquiv_iff {ι κ : Type*} {f : (ι → ℝ) ≃ᵃ[ℝ] (κ → ℝ)}
    (hf : IsUnimodularAffineEquiv f) (P : Set (ι → ℝ)) :
    HasLogConcaveHStar (f '' P) ↔ HasLogConcaveHStar P := by
  simp [hasLogConcaveHStar_iff, hStarPoly_image_affineEquiv hf P]

/-- A nonnegative, internal-zero-free log-concave $h^*$-polynomial has a unimodal $h^*$-vector.
-/
theorem HasLogConcaveHStar.hasUnimodalHStar {ι : Type*} {P : Set (ι → ℝ)}
    (hlc : HasLogConcaveHStar P) (hnonneg : ∀ j : ℕ, 0 ≤ (hStarPoly P).coeff j)
    (hnoz : HasNoInternalZerosFin
      (fun i : Fin ((hStarPoly P).natDegree + 1) ↦ (hStarPoly P).coeff i.val)) :
    HasUnimodalHStar P := by
  set s := (hStarPoly P).natDegree
  set d := affineDim P
  have hsd : s ≤ d := natDegree_hStarPoly_le P
  obtain ⟨k₀, hk₀⟩ := (hlc.isUnimodalFin (Nat.succ_pos s) (fun i ↦ hnonneg i.val) hnoz)
  refine ⟨⟨k₀.val, Nat.lt_of_lt_of_le k₀.isLt (Nat.succ_le_succ hsd)⟩, ?_, ?_⟩
  · intro i j hij hjk
    have hj_le : j.val ≤ s := Nat.le_of_lt_succ (lt_of_le_of_lt (Fin.mk_le_mk.mp hjk) k₀.isLt)
    have hi_le : i.val ≤ s := (Fin.mk_le_mk.mp hij).trans hj_le
    exact hk₀.mono_left (i := ⟨i.val, Nat.lt_succ_of_le hi_le⟩)
      (j := ⟨j.val, Nat.lt_succ_of_le hj_le⟩)
      (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hij))
      (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hjk))
  · intro i j hki hij
    by_cases hj : j.val ≤ s
    · have hi_le : i.val ≤ s := (Fin.mk_le_mk.mp hij).trans hj
      exact hk₀.anti_right (i := ⟨i.val, Nat.lt_succ_of_le hi_le⟩)
        (j := ⟨j.val, Nat.lt_succ_of_le hj⟩)
        (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hki))
        (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hij))
    · have hj_gt : s < j.val := Nat.lt_of_not_ge hj
      simp only [hStarVec_apply, Polynomial.coeff_eq_zero_of_natDegree_lt hj_gt]
      exact hnonneg i.val

end EhrhartAndHStar

/-! ### 4. Open IDP Unimodality Conjecture -/

section OpenConjecture

/-- **IDP Unimodality Conjecture** (Schepers–Van Langenhoven 2013, Question 1.1;
Ferroni–Higashitani 2024, Conjecture 1.1): every nonempty IDP lattice polytope in $\mathbb{R}^n$
has a unimodal $h^*$-vector. -/
def IDPUnimodalityConjecture : Prop :=
  ∀ (n : ℕ) (P : Set (Fin n → ℝ)), P.Nonempty → HasIDP P → HasUnimodalHStar P

/-- Definitional characterization of `LatticePolytope.IDPUnimodalityConjecture`. -/
theorem idpUnimodalityConjecture_def :
    IDPUnimodalityConjecture =
      (∀ (n : ℕ) (P : Set (Fin n → ℝ)), P.Nonempty → HasIDP P → HasUnimodalHStar P) := by rfl

@[simp, grind =] lemma idpUnimodalityConjecture_iff :
    IDPUnimodalityConjecture ↔
      ∀ (n : ℕ) (P : Set (Fin n → ℝ)), P.Nonempty → HasIDP P → HasUnimodalHStar P := Iff.rfl

/-- Dropping `P.Nonempty` in `IDPUnimodalityConjecture` gives an equivalent statement, because
`hStarVec ∅` has length $1$ and is trivially unimodal. -/
theorem idpUnimodalityConjecture_iff_nonempty_dropped :
    IDPUnimodalityConjecture ↔
      ∀ (n : ℕ) (P : Set (Fin n → ℝ)), HasIDP P → HasUnimodalHStar P := by
  refine ⟨fun h n P hP ↦ ?_, fun h n P _ hP ↦ h n P hP⟩
  by_cases hne : P.Nonempty
  · exact h n P hne hP
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine ⟨⟨0, Nat.succ_pos _⟩, fun i j hij hjk ↦ ?_, fun i j hki hij ↦ ?_⟩
    · have hk0 : affineDim (∅ : Set (Fin n → ℝ)) = 0 := by simp [affineDim_def]
      have hi := i.isLt
      have hj := j.isLt
      have heq : i = j := Fin.ext (by omega)
      subst heq; exact le_rfl
    · have hk0 : affineDim (∅ : Set (Fin n → ℝ)) = 0 := by simp [affineDim_def]
      have hi := i.isLt
      have hj := j.isLt
      have heq : i = j := Fin.ext (by omega)
      subst heq; exact le_rfl

/-- Universe-polymorphic equivalence under standard Lean axioms: `IDPUnimodalityConjecture` holds
if and only if every nonempty IDP lattice polytope over any finite coordinate type $\iota$ in
universe $u$ has a unimodal $h^*$-vector. -/
theorem idpUnimodalityConjecture_iff_forall_finite.{u} :
    IDPUnimodalityConjecture ↔
      ∀ {ι : Type u} [Finite ι] (P : Set (ι → ℝ)), P.Nonempty → HasIDP P → HasUnimodalHStar P := by
  refine ⟨fun h ι _ P hPne hPidp ↦ ?_, fun h n P hPne hPidp ↦ ?_⟩
  · obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
    have h1 := h n (reindexPolytope e P) (reindexPolytope_nonempty e hPne)
      (hPidp.reindexPolytope e)
    exact (hasUnimodalHStar_reindexPolytope_iff e P).mp h1
  · let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    have h1 := h (reindexPolytope e.symm P) (reindexPolytope_nonempty e.symm hPne)
      (hPidp.reindexPolytope e.symm)
    exact (hasUnimodalHStar_reindexPolytope_iff e.symm P).mp h1

end OpenConjecture

/-! ### 5. Positive and negative witnesses -/

section Witnesses

/-- The $2$-dimensional unit square $[0, 1]^2 \subseteq \mathbb{R}^2$. -/
def unitSquare2D : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

/-- Definitional characterization of `unitSquare2D`. -/
theorem unitSquare2D_def :
    unitSquare2D = {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1} := by rfl

@[simp, grind =] lemma mem_unitSquare2D_iff {x : Fin 2 → ℝ} :
    x ∈ unitSquare2D ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := Iff.rfl

private def unitSquare2DVerts : Finset (Fin 2 → ℤ) :=
  {![0, 0], ![1, 0], ![0, 1], ![1, 1]}

private lemma unitSquare2D_eq_latticePolytope :
    unitSquare2D = latticePolytope unitSquare2DVerts := by
  ext x
  rw [mem_unitSquare2D_iff, mem_latticePolytope_iff_exists_weights]
  constructor
  · intro hx
    have hx0 := hx 0; have hx1 := hx 1
    let v00 : unitSquare2DVerts := ⟨![0, 0], by simp [unitSquare2DVerts]⟩
    let v10 : unitSquare2DVerts := ⟨![1, 0], by simp [unitSquare2DVerts]⟩
    let v01 : unitSquare2DVerts := ⟨![0, 1], by simp [unitSquare2DVerts]⟩
    let v11 : unitSquare2DVerts := ⟨![1, 1], by simp [unitSquare2DVerts]⟩
    have huniv : (Finset.univ : Finset unitSquare2DVerts) = {v00, v10, v01, v11} := by
      ext ⟨z, hz⟩
      simp only [unitSquare2DVerts, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> simp [v00, v10, v01, v11]
    let w : unitSquare2DVerts → ℝ := fun v ↦
      if v = v00 then (1 - x 0) * (1 - x 1)
      else if v = v10 then x 0 * (1 - x 1)
      else if v = v01 then (1 - x 0) * x 1
      else x 0 * x 1
    have hne01 : v00 ≠ v10 := fun h ↦
      (by decide : (![0, 0] : Fin 2 → ℤ) ≠ ![1, 0]) (congrArg (·.val) h)
    have hne02 : v00 ≠ v01 := fun h ↦
      (by decide : (![0, 0] : Fin 2 → ℤ) ≠ ![0, 1]) (congrArg (·.val) h)
    have hne03 : v00 ≠ v11 := fun h ↦
      (by decide : (![0, 0] : Fin 2 → ℤ) ≠ ![1, 1]) (congrArg (·.val) h)
    have hne12 : v10 ≠ v01 := fun h ↦
      (by decide : (![1, 0] : Fin 2 → ℤ) ≠ ![0, 1]) (congrArg (·.val) h)
    have hne13 : v10 ≠ v11 := fun h ↦
      (by decide : (![1, 0] : Fin 2 → ℤ) ≠ ![1, 1]) (congrArg (·.val) h)
    have hne23 : v01 ≠ v11 := fun h ↦
      (by decide : (![0, 1] : Fin 2 → ℤ) ≠ ![1, 1]) (congrArg (·.val) h)
    refine ⟨w, fun v ↦ ?_, ?_, funext fun i ↦ ?_⟩
    · dsimp only [w]
      split_ifs <;> nlinarith
    · rw [huniv, Finset.sum_insert (by simp [hne01, hne02, hne03]),
        Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
        Finset.sum_singleton]
      simp only [w, hne01.symm, hne02.symm, hne03.symm, hne12.symm, hne13.symm, hne23.symm,
        ↓reduceIte]
      ring
    · rw [Finset.sum_apply, huniv, Finset.sum_insert (by simp [hne01, hne02, hne03]),
        Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
        Finset.sum_singleton]
      simp only [Pi.smul_apply, smul_eq_mul, w, hne01.symm, hne02.symm, hne03.symm, hne12.symm,
        hne13.symm, hne23.symm, ↓reduceIte, intCast_apply, v00, v10, v01, v11]
      fin_cases i <;> simp <;> ring
  · rintro ⟨c, hc0, hcsum, rfl⟩ i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, intCast_apply]
    have hbd : ∀ v : unitSquare2DVerts, 0 ≤ (v.val i : ℝ) ∧ (v.val i : ℝ) ≤ 1 := fun ⟨v, hv⟩ ↦ by
      simp only [unitSquare2DVerts, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> fin_cases i <;> norm_num
    refine ⟨Finset.sum_nonneg fun v _ ↦ mul_nonneg (hc0 v) (hbd v).1, ?_⟩
    calc ∑ v : unitSquare2DVerts, c v * (v.val i : ℝ)
        ≤ ∑ v : unitSquare2DVerts, c v * 1 :=
          Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hbd v).2 (hc0 v)
      _ = 1 := by simpa using hcsum

/-- Positive witness: `unitSquare2D` is a lattice polytope. -/
theorem isLatticePolytope_unitSquare2D : IsLatticePolytope unitSquare2D :=
  ⟨unitSquare2DVerts, unitSquare2D_eq_latticePolytope⟩

/-- Positive witness: `unitSquare2D` has the integer decomposition property (`HasIDP`). -/
theorem unitSquare2D_hasIDP : HasIDP unitSquare2D :=
  ⟨isLatticePolytope_unitSquare2D, by rw [unitSquare2D_def]; exact isIDP_unitCube⟩

/-- Positive witness: `unitSquare2D` is very ample. -/
theorem unitSquare2D_isVeryAmple : IsVeryAmple unitSquare2D := unitSquare2D_hasIDP.isVeryAmple

/-- Exact $h^*$-polynomial of `unitSquare2D`: $h^*([0,1]^2; X) = 1 + X$. -/
theorem hStarPoly_unitSquare2D : hStarPoly unitSquare2D = 1 + Polynomial.X := by
  have hdim : affineDim unitSquare2D = 2 := by
    refine affineDim_eq_card_of_nonempty_interior ⟨fun _ ↦ 1 / 2, ?_⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨1 / 4, by norm_num, fun y hy i ↦ ?_⟩
    have hdist : |y i - 1 / 2| < 1 / 4 := by
      have h1 : ‖(y - fun _ : Fin 2 ↦ (1 / 2 : ℝ)) i‖ < 1 / 4 :=
        lt_of_le_of_lt (norm_le_pi_norm (y - fun _ : Fin 2 ↦ (1 / 2 : ℝ)) i) hy
      simpa [Pi.sub_apply, Real.norm_eq_abs] using h1
    have := abs_lt.mp hdist
    exact ⟨by linarith, by linarith⟩
  have hehr : ∀ q : ℕ, ehrCount unitSquare2D q = (q + 1) ^ 2 := fun q ↦ by
    have hset : latticeSet unitSquare2D q = {z : Fin 2 → ℤ | ∀ i, 0 ≤ z i ∧ z i ≤ (q : ℤ)} := by
      ext z; rw [mem_latticeSet, Set.mem_smul_set]
      constructor
      · rintro ⟨x, hx, hqx⟩ i
        have hi : (z i : ℝ) = (q : ℝ) * x i := (congrFun hqx i).symm
        exact ⟨by exact_mod_cast (hi ▸ mul_nonneg (Nat.cast_nonneg q) (hx i).1 : (0 : ℝ) ≤ z i),
          by exact_mod_cast (hi ▸ mul_le_of_le_one_right (Nat.cast_nonneg q) (hx i).2 :
            (z i : ℝ) ≤ q)⟩
      · intro hz
        by_cases hq : q = 0
        · subst hq
          refine ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, funext fun i ↦ ?_⟩
          have hz0 : z i = 0 := le_antisymm (hz i).2 (hz i).1
          simp [hz0]
        · have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
          refine ⟨fun i ↦ (z i : ℝ) / (q : ℝ), fun i ↦ ⟨div_nonneg (by exact_mod_cast (hz i).1)
            hqpos.le, (div_le_one hqpos).mpr (by exact_mod_cast (hz i).2)⟩,
            funext fun i ↦ mul_div_cancel₀ _ hqpos.ne'⟩
    have heq : latticeSet unitSquare2D q ≃ Fin (q + 1) × Fin (q + 1) :=
      { toFun := fun z ↦
          ⟨⟨(z.val 0).toNat, by have := (Set.ext_iff.mp hset z.val).mp z.property 0; omega⟩,
           ⟨(z.val 1).toNat, by have := (Set.ext_iff.mp hset z.val).mp z.property 1; omega⟩⟩
        invFun := fun p ↦ ⟨fun i ↦ if i = 0 then (p.1.val : ℤ) else (p.2.val : ℤ),
          (Set.ext_iff.mp hset _).mpr fun i ↦ by fin_cases i <;> simp <;> omega⟩
        left_inv := fun z ↦ by
          have hz := (Set.ext_iff.mp hset z.val).mp z.property
          ext i; fin_cases i
          · exact Int.toNat_of_nonneg (hz 0).1
          · exact Int.toNat_of_nonneg (hz 1).1
        right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp }
    rw [ehrCount_def, ← Nat.card_coe_set_eq, Nat.card_congr heq, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fin, sq]
  have hser : (1 - PowerSeries.X : PowerSeries ℝ) ^ (2 + 1) * ehrhartSeries unitSquare2D =
      ((1 + Polynomial.X : ℝ[X]) : PowerSeries ℝ) := by
    have hmul : ∀ m : ℕ, (ehrCount unitSquare2D m : ℝ) =
        ∑ j ∈ Finset.range (2 + 1),
          (1 + Polynomial.X : ℝ[X]).coeff j * ((m + 2 - j).choose 2 : ℝ) := fun m ↦ by
      rw [hehr m]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
      have hc0 : ((m + 2).choose 2 : ℝ) = ((m + 2 : ℝ) * (m + 1)) / 2 := by
        have hnat : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
          rw [Nat.choose_two_right]
          have hdvd : 2 ∣ (m + 2) * (m + 1) := by
            simpa [Nat.mul_comm] using (Nat.even_mul_succ_self (m + 1)).two_dvd
          exact Nat.mul_div_cancel' hdvd
        have hr : (2 : ℝ) * ((m + 2).choose 2 : ℝ) = (m + 2 : ℝ) * (m + 1) := by
          exact_mod_cast hnat
        linarith
      have hc1 : ((m + 1).choose 2 : ℝ) = ((m + 1 : ℝ) * m) / 2 := by
        have hnat : 2 * (m + 1).choose 2 = (m + 1) * m := by
          rw [Nat.choose_two_right]
          have hdvd : 2 ∣ (m + 1) * m := by
            simpa [Nat.mul_comm] using (Nat.even_mul_succ_self m).two_dvd
          exact Nat.mul_div_cancel' hdvd
        have hr : (2 : ℝ) * ((m + 1).choose 2 : ℝ) = (m + 1 : ℝ) * m := by exact_mod_cast hnat
        linarith
      have hsub1 : m + 2 - 1 = m + 1 := by omega
      rw [Nat.sub_zero, hsub1, hc0, hc1]
      norm_num
      ring
    have hdeg : (1 + Polynomial.X : ℝ[X]).natDegree ≤ affineDim unitSquare2D := by
      rw [hdim]; exact (Polynomial.natDegree_add_le 1 Polynomial.X).trans
        (max_le (by simp) (Polynomial.natDegree_X_le.trans (by omega)))
    have hres := hStarPoly_eq_of_ehrCount_eq_sum_choose hdeg (fun m ↦ by simpa [hdim] using hmul m)
    have hrat := hres.1
    rw [hasEhrhartRationalSeries_iff, hdim, hres.2] at hrat
    exact hrat
  have hdeg : (1 + Polynomial.X : ℝ[X]).natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le 1 Polynomial.X).trans
      (max_le (by simp) (Polynomial.natDegree_X_le.trans (by omega)))
  exact hStarPoly_eq_of_one_sub_X_pow_mul_ehrhartSeries hdim hdeg hser

/-- Positive witness: `unitSquare2D` has a log-concave $h^*$-vector. -/
theorem unitSquare2D_hasLogConcaveHStar : HasLogConcaveHStar unitSquare2D := by
  rw [hasLogConcaveHStar_iff, hStarPoly_unitSquare2D]
  have hdeg : (1 + Polynomial.X : ℝ[X]).natDegree = 1 := by
    rw [add_comm]; exact Polynomial.natDegree_X_add_C 1
  intro k hk
  omega

/-- Positive witness: `unitSquare2D` has a unimodal $h^*$-vector. -/
theorem unitSquare2D_hasUnimodalHStar : HasUnimodalHStar unitSquare2D := by
  have hpos : ∀ m : ℕ, m ≤ (hStarPoly unitSquare2D).natDegree →
      0 < (hStarPoly unitSquare2D).coeff m := fun m hm ↦ by
    rw [hStarPoly_unitSquare2D] at hm ⊢
    have hdeg : (1 + Polynomial.X : ℝ[X]).natDegree = 1 := by
      rw [add_comm]; exact Polynomial.natDegree_X_add_C 1
    rw [hdeg] at hm
    rcases m with _ | _ | m
    · simp
    · simp [Polynomial.coeff_one, Polynomial.coeff_X]
    · omega
  refine unitSquare2D_hasLogConcaveHStar.hasUnimodalHStar (fun j ↦ ?_)
    fun _ j _ _ _ _ _ ↦ hpos j.val (Nat.le_of_lt_succ j.isLt)
  rw [hStarPoly_unitSquare2D]
  rcases j with _ | _ | _ <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]

/-- The $0$-dimensional singleton lattice polytope $\{0\} \subseteq \mathbb{R}^1$. -/
def singletonZero1D : Set (Fin 1 → ℝ) := {0}

/-- Definitional characterization of `singletonZero1D`. -/
theorem singletonZero1D_def : singletonZero1D = ({0} : Set (Fin 1 → ℝ)) := by rfl

/-- Base-case witness: `singletonZero1D` has the integer decomposition property (`HasIDP`). -/
theorem singletonZero1D_hasIDP : HasIDP singletonZero1D :=
  ⟨⟨{0}, by simp [singletonZero1D_def, intCast_zero]⟩,
    by simpa [singletonZero1D_def, intCast_zero] using isIDP_singleton_intCast (0 : Fin 1 → ℤ)⟩

/-- Base-case witness: `singletonZero1D` has a unimodal $h^*$-vector. -/
theorem singletonZero1D_hasUnimodalHStar : HasUnimodalHStar singletonZero1D := by
  refine ⟨⟨0, Nat.succ_pos _⟩, fun i j hij hjk ↦ ?_, fun i j hki hij ↦ ?_⟩
  · have hdim : affineDim singletonZero1D = 0 := by
      simp [singletonZero1D_def, affineDim_def]
    have hi := i.isLt
    have hj := j.isLt
    have : i = j := Fin.ext (by omega)
    subst this; exact le_rfl
  · have hdim : affineDim singletonZero1D = 0 := by
      simp [singletonZero1D_def, affineDim_def]
    have hi := i.isLt
    have hj := j.isLt
    have : i = j := Fin.ext (by omega)
    subst this; exact le_rfl

/-- Vertex set of the $3$-dimensional parity simplex
$\mathrm{conv}\{(0,0,0), (1,1,0), (1,0,1), (0,1,1)\} \subseteq \mathbb{R}^3$. -/
@[expose] def paritySimplex3DVerts : Finset (Fin 3 → ℤ) :=
  evenSumTetrahedronVertices

/-- Definitional characterization of `paritySimplex3DVerts`. -/
theorem paritySimplex3DVerts_def :
    paritySimplex3DVerts = evenSumTetrahedronVertices := by rfl

/-- The $3$-dimensional parity simplex
$\mathrm{conv}\{(0,0,0), (1,1,0), (1,0,1), (0,1,1)\} \subseteq \mathbb{R}^3$ (an empty
lattice tetrahedron of normalized volume $2$ containing $(1,1,1)$ in its double). -/
@[expose] def paritySimplex3D : Set (Fin 3 → ℝ) := evenSumTetrahedron

/-- Bridge identifying `paritySimplex3D` with `LatticePolytope.evenSumTetrahedron`. -/
theorem paritySimplex3D_eq_evenSumTetrahedron :
    paritySimplex3D = evenSumTetrahedron := by rfl

/-- Definitional characterization of `paritySimplex3D`. -/
theorem paritySimplex3D_def : paritySimplex3D = latticePolytope paritySimplex3DVerts := by
  rw [paritySimplex3D, paritySimplex3DVerts, evenSumTetrahedron_def, latticePolytope_def]

/-- `paritySimplex3D` is a lattice polytope. -/
theorem isLatticePolytope_paritySimplex3D : IsLatticePolytope paritySimplex3D :=
  isLatticePolytope_evenSumTetrahedron

/-- Negative/sharpness witness: `paritySimplex3D` fails `HasIntegerDecompAt` at every dilation
$k \ge 2$, because $(1, 1, 1) \in k P \cap \mathbb{Z}^3$ has odd coordinate sum while every
lattice point in $P$ has even coordinate sum. -/
theorem paritySimplex3D_not_hasIntegerDecompAt {k : ℕ} (hk : 2 ≤ k) :
    ¬ HasIntegerDecompAt paritySimplex3D k :=
  evenSumTetrahedron_not_hasIntegerDecompAt hk

/-- Negative witness: `paritySimplex3D` is not very ample. -/
theorem paritySimplex3D_not_isVeryAmple : ¬ IsVeryAmple paritySimplex3D := by
  rintro ⟨_, N, hN, h⟩
  exact paritySimplex3D_not_hasIntegerDecompAt (by omega : 2 ≤ max N 2)
    (h (max N 2) (le_max_left N 2))

/-- Negative witness: `paritySimplex3D` does not have the integer decomposition property. -/
theorem paritySimplex3D_not_hasIDP : ¬ HasIDP paritySimplex3D :=
  fun h ↦ not_isIDP_evenSumTetrahedron h.isIDP

end Witnesses

end LatticePolytope

