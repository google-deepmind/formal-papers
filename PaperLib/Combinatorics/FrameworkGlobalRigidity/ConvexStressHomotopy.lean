module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.ConvexStressKernel

import Mathlib.Algebra.Order.Star.Real

/-!
# Explicit PSD Stress Construction and Homotopy for Convex Polygons

Supporting module for `PaperLib.Combinatorics.FrameworkGlobalRigidity.ConvexPolygonStress`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), covering Steps 2 and 3
of Connelly's convex polygon stress-matrix theorem:

* **Explicit PSD stress construction (Step 2)**: planar $K_4$ stress synthesis
  (`EuclideanGeometry.quadK4Stress`) and inductive Grassmann--Plücker weighting producing an
  equilibrium stress $\omega_0$ strictly positive on boundary edges, non-positive on chords, and
  satisfying $\Omega(\omega_0) \succeq 0$
  (`EuclideanGeometry.exists_posSemidef_stressMatrix_of_isStrictlyPosConvex`).
* **Homotopy to positive semidefiniteness (Step 3)**: Rayleigh-quotient continuity on
  $(\mathrm{im}(A_p))^\perp \cap S^{n-1}$ upgrades every complete-graph or subgraph equilibrium
  stress $\omega$ of a strictly positively convex $n$-gon ($4 \le n$) with positive boundary and
  non-positive interior weights to $\Omega(\omega) \succeq 0$ and
  $\mathrm{rank}(\Omega(\omega)) = n - 3$, together with the triangular $n = 3$ obstruction
  (`EuclideanGeometry.not_exists_pos_boundary_equilibriumStress_three`).

## Main declarations

* `EuclideanGeometry.quadK4StressVec`, `EuclideanGeometry.quadK4Stress`,
  `EuclideanGeometry.posSemidef_stressMatrix_quadK4Stress`,
  `EuclideanGeometry.isEquilibriumStress_quadK4Stress`.
* `EuclideanGeometry.exists_posSemidef_stressMatrix_of_isStrictlyPosConvex`.
* `EuclideanGeometry.posSemidef_and_rank_stressMatrix_of_isStrictlyPosConvex`,
  `EuclideanGeometry.posSemidef_and_rank_stressMatrix_of_isStrictlyPosConvex_graph_nonpos`,
  `EuclideanGeometry.posSemidef_and_rank_stressMatrix_of_isStrictlyPosConvex_graph`,
  `EuclideanGeometry.not_exists_pos_boundary_equilibriumStress_three`.

*
, Steps 2 and 3 of Connelly (1982), *Invent. Math.* 66,
  Theorem 5:
  * `quadK4StressVec`, `quadK4StressVec_def`,
    `quadK4StressVec_zero`, `quadK4StressVec_one`, `quadK4StressVec_two`, `quadK4StressVec_three`,
    `quadK4Stress`, `quadK4Stress_def`, `quadK4Stress_apply`.
  * `sum_quadK4StressVec_eq_zero`,
    `sum_quadK4StressVec_smul_eq_zero`, `quadK4Stress_diag`, `quadK4Stress_symm`,
    `stressMatrix_quadK4Stress_eq_vecMulVec`, `posSemidef_stressMatrix_quadK4Stress`,
    `isEquilibriumStress_quadK4Stress`, `exists_posSemidef_stressMatrix_of_isStrictlyPosConvex`.
  *
    `posSemidef_and_rank_stressMatrix_of_isStrictlyPosConvex`,
    `posSemidef_and_rank_stressMatrix_of_isStrictlyPosConvex_graph_nonpos`,
    `posSemidef_and_rank_stressMatrix_of_isStrictlyPosConvex_graph`,
    `not_exists_pos_boundary_equilibriumStress_three`.

## References

* Bryan Chen, Robert Connelly, Anthony Nixon, Louis Theran, *Universal rigidity on the line,
  point order*, arXiv:2104.01892 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix RealInnerProductSpace

namespace EuclideanGeometry

/-! ### Section 3: Explicit PSD Equilibrium Stress Construction (Step 2) -/

section QuadK4Stress

/-- Signed-area nullspace vector $v \in \mathbb{R}^4$ satisfying $\sum_r v_r = 0$ and
$\sum_r v_r P_r = 0$ for four planar points $A, B, C, D \in \mathbb{R}^2$. -/
noncomputable def quadK4StressVec (A B C D : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  ![stdPlaneOrientation.areaForm (C - B) (D - B),
    -stdPlaneOrientation.areaForm (C - A) (D - A),
    stdPlaneOrientation.areaForm (B - A) (D - A),
    -stdPlaneOrientation.areaForm (B - A) (C - A)]

/-- Definitional unfolding of `EuclideanGeometry.quadK4StressVec`. -/
theorem quadK4StressVec_def (A B C D : EuclideanSpace ℝ (Fin 2)) :
    quadK4StressVec A B C D =
      ![stdPlaneOrientation.areaForm (C - B) (D - B),
        -stdPlaneOrientation.areaForm (C - A) (D - A),
        stdPlaneOrientation.areaForm (B - A) (D - A),
        -stdPlaneOrientation.areaForm (B - A) (C - A)] := rfl

@[simp, grind =] theorem quadK4StressVec_zero (A B C D : EuclideanSpace ℝ (Fin 2)) :
    quadK4StressVec A B C D 0 = stdPlaneOrientation.areaForm (C - B) (D - B) := rfl

@[simp, grind =] theorem quadK4StressVec_one (A B C D : EuclideanSpace ℝ (Fin 2)) :
    quadK4StressVec A B C D 1 = -stdPlaneOrientation.areaForm (C - A) (D - A) := rfl

@[simp, grind =] theorem quadK4StressVec_two (A B C D : EuclideanSpace ℝ (Fin 2)) :
    quadK4StressVec A B C D 2 = stdPlaneOrientation.areaForm (B - A) (D - A) := rfl

@[simp, grind =] theorem quadK4StressVec_three (A B C D : EuclideanSpace ℝ (Fin 2)) :
    quadK4StressVec A B C D 3 = -stdPlaneOrientation.areaForm (B - A) (C - A) := rfl

/-- The barycentric coordinate sum of `quadK4StressVec` vanishes identically. -/
theorem sum_quadK4StressVec_eq_zero (A B C D : EuclideanSpace ℝ (Fin 2)) :
    ∑ r : Fin 4, quadK4StressVec A B C D r = 0 := by
  rw [Fin.sum_univ_four]
  simp only [quadK4StressVec_zero, quadK4StressVec_one, quadK4StressVec_two, quadK4StressVec_three,
    stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
  ring

/-- The affine-dependence vector sum $\sum_r v_r P_r$ of `quadK4StressVec` vanishes identically
for every quadruple $(A, B, C, D)$ in $\mathbb{R}^2$. -/
theorem sum_quadK4StressVec_smul_eq_zero (A B C D : EuclideanSpace ℝ (Fin 2)) :
    ∑ r : Fin 4, quadK4StressVec A B C D r • (![A, B, C, D] r) = 0 := by
  ext c
  have h0 : ![A, B, C, D] 0 = A := rfl
  have h1 : ![A, B, C, D] 1 = B := rfl
  have h2 : ![A, B, C, D] 2 = C := rfl
  have h3 : ![A, B, C, D] 3 = D := rfl
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  simp only [PiLp.add_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul,
    quadK4StressVec_zero, quadK4StressVec_one, quadK4StressVec_two, quadK4StressVec_three,
    stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
  fin_cases c <;> dsimp <;> ring

/-- Canonical rank-one equilibrium stress $\omega(r, s) = -v_r v_s$ ($r \ne s$), $0$ ($r = s$)
on $K_4$ for four planar points $A, B, C, D \in \mathbb{R}^2$. -/
noncomputable def quadK4Stress (A B C D : EuclideanSpace ℝ (Fin 2)) (r s : Fin 4) : ℝ :=
  if r = s then 0 else -quadK4StressVec A B C D r * quadK4StressVec A B C D s

/-- Definitional unfolding of `EuclideanGeometry.quadK4Stress`. -/
theorem quadK4Stress_def (A B C D : EuclideanSpace ℝ (Fin 2)) :
    quadK4Stress A B C D = fun r s ↦
      if r = s then 0 else -quadK4StressVec A B C D r * quadK4StressVec A B C D s := rfl

/-- Evaluation formula for `EuclideanGeometry.quadK4Stress`. -/
@[simp, grind =] theorem quadK4Stress_apply (A B C D : EuclideanSpace ℝ (Fin 2)) (r s : Fin 4) :
    quadK4Stress A B C D r s =
      if r = s then 0 else -quadK4StressVec A B C D r * quadK4StressVec A B C D s := rfl

/-- Diagonal entries of `EuclideanGeometry.quadK4Stress` vanish. -/
@[grind =] theorem quadK4Stress_diag (A B C D : EuclideanSpace ℝ (Fin 2)) (r : Fin 4) :
    quadK4Stress A B C D r r = 0 := by simp

/-- Symmetry of `EuclideanGeometry.quadK4Stress`. -/
theorem quadK4Stress_symm (A B C D : EuclideanSpace ℝ (Fin 2)) (r s : Fin 4) :
    quadK4Stress A B C D r s = quadK4Stress A B C D s r := by
  by_cases hrs : r = s
  · subst hrs; rfl
  · simp [hrs, Ne.symm hrs, mul_comm]

/-- Rank-one outer-product factorization $\Omega(\mathrm{quadK4Stress}\,A\,B\,C\,D) = v v^\top$. -/
theorem stressMatrix_quadK4Stress_eq_vecMulVec (A B C D : EuclideanSpace ℝ (Fin 2)) :
    stressMatrix (quadK4Stress A B C D) =
      Matrix.vecMulVec (quadK4StressVec A B C D) (quadK4StressVec A B C D) := by
  ext r s
  rw [Matrix.vecMulVec_apply]
  by_cases hrs : r = s
  · subst hrs
    rw [stressMatrix_apply_diag]
    have hsum : ∑ k ∈ Finset.univ.erase r, quadK4StressVec A B C D k =
        -quadK4StressVec A B C D r := by
      have htot := sum_quadK4StressVec_eq_zero A B C D
      rw [← Finset.add_sum_erase Finset.univ (quadK4StressVec A B C D) (Finset.mem_univ r)]
        at htot
      linarith
    calc ∑ k ∈ Finset.univ.erase r, quadK4Stress A B C D r k
        = ∑ k ∈ Finset.univ.erase r,
            (-quadK4StressVec A B C D r) * quadK4StressVec A B C D k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkr : r ≠ k := (Finset.ne_of_mem_erase hk).symm
          simp [quadK4Stress_apply, hkr]
      _ = (-quadK4StressVec A B C D r) * ∑ k ∈ Finset.univ.erase r, quadK4StressVec A B C D k := by
          rw [← Finset.mul_sum]
      _ = quadK4StressVec A B C D r * quadK4StressVec A B C D r := by
          rw [hsum]; ring
  · rw [stressMatrix_apply_of_ne _ hrs]
    simp [quadK4Stress_apply, hrs]

/-- The stress matrix of `EuclideanGeometry.quadK4Stress` is positive semidefinite for any
planar quadruple $(A, B, C, D)$. -/
theorem posSemidef_stressMatrix_quadK4Stress (A B C D : EuclideanSpace ℝ (Fin 2)) :
    (stressMatrix (quadK4Stress A B C D)).PosSemidef := by
  rw [stressMatrix_quadK4Stress_eq_vecMulVec]
  simpa using Matrix.posSemidef_vecMulVec_self_star (quadK4StressVec A B C D)

/-- `EuclideanGeometry.quadK4Stress A B C D` is an equilibrium stress on $(K_4, ![A, B, C, D])$. -/
theorem isEquilibriumStress_quadK4Stress (A B C D : EuclideanSpace ℝ (Fin 2)) :
    IsEquilibriumStress (⊤ : SimpleGraph (Fin 4)) ![A, B, C, D] (quadK4Stress A B C D) := by
  refine ⟨⟨fun r s ↦ quadK4Stress_symm A B C D r s, fun r s hnot ↦ ?_⟩, fun r ↦ ?_⟩
  · have hrs : r = s := by by_contra hne; exact hnot hne
    subst hrs; exact quadK4Stress_diag A B C D r
  · rw [← sum_stressMatrix_smul (quadK4Stress_diag A B C D) ![A, B, C, D] r,
      stressMatrix_quadK4Stress_eq_vecMulVec]
    simp_rw [Matrix.vecMulVec_apply, ← smul_smul, ← Finset.smul_sum,
      sum_quadK4StressVec_smul_eq_zero, smul_zero]

end QuadK4Stress

section Step2Existence

private def embedStress {k n : ℕ} (κ : Fin k ↪ Fin n) (ω : Fin k → Fin k → ℝ)
    (i j : Fin n) : ℝ :=
  ∑ r : Fin k, ∑ s : Fin k, if κ r = i ∧ κ s = j then ω r s else 0

private lemma embedStress_apply_image {k n : ℕ} (κ : Fin k ↪ Fin n) (ω : Fin k → Fin k → ℝ)
    (r s : Fin k) : embedStress κ ω (κ r) (κ s) = ω r s := by
  dsimp [embedStress]
  rw [Finset.sum_eq_single r _ (by simp)]
  · rw [Finset.sum_eq_single s _ (by simp)]
    · simp
    · intro s' _ hs'; simp [κ.injective.ne hs']
  · intro r' _ hr'
    exact Finset.sum_eq_zero fun s' _ ↦ by simp [κ.injective.ne hr']

private lemma embedStress_eq_zero_of_not_mem {k n : ℕ} (κ : Fin k ↪ Fin n)
    (ω : Fin k → Fin k → ℝ) {i j : Fin n} (h : i ∉ Set.range κ ∨ j ∉ Set.range κ) :
    embedStress κ ω i j = 0 := by
  dsimp [embedStress]
  refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
  split_ifs with hij
  · rcases h with hi | hj
    · exact (hi ⟨r, hij.1⟩).elim
    · exact (hj ⟨s, hij.2⟩).elim
  · rfl

private lemma embedStress_symm {k n : ℕ} (κ : Fin k ↪ Fin n) {ω : Fin k → Fin k → ℝ}
    (hsym : ∀ r s : Fin k, ω r s = ω s r) (i j : Fin n) :
    embedStress κ ω i j = embedStress κ ω j i := by
  dsimp [embedStress]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs with h1 h2 h2
  · exact hsym r s
  · exact (h2 ⟨h1.2, h1.1⟩).elim
  · exact (h1 ⟨h2.2, h2.1⟩).elim
  · rfl

private lemma isEquilibriumStress_embedStress {k n : ℕ} (κ : Fin k ↪ Fin n)
    {p : Fin n → EuclideanSpace ℝ (Fin 2)} {ω : Fin k → Fin k → ℝ}
    (hω : IsEquilibriumStress (⊤ : SimpleGraph (Fin k)) (fun r ↦ p (κ r)) ω) :
    IsEquilibriumStress (⊤ : SimpleGraph (Fin n)) p (embedStress κ ω) := by
  refine ⟨⟨embedStress_symm κ hω.1.symm, fun i j hnot ↦ ?_⟩, fun i ↦ ?_⟩
  · have hij : i = j := by by_contra hne; exact hnot hne
    subst hij
    dsimp [embedStress]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs with hrs
    · have heq : r = s := κ.injective (hrs.1.trans hrs.2.symm)
      subst heq; exact hω.1.diag_eq_zero r
    · rfl
  · by_cases hi : i ∈ Set.range κ
    · obtain ⟨r, rfl⟩ := hi
      have heq_sum : ∑ j : Fin n, embedStress κ ω (κ r) j • (p (κ r) - p j) =
          ∑ s : Fin k, ω r s • (p (κ r) - p (κ s)) := by
        have huniv : ∀ j : Fin n, j ∉ Set.range κ →
            embedStress κ ω (κ r) j • (p (κ r) - p j) = 0 := fun j hj ↦ by
          rw [embedStress_eq_zero_of_not_mem κ ω (Or.inr hj), zero_smul]
        calc ∑ j : Fin n, embedStress κ ω (κ r) j • (p (κ r) - p j)
            = ∑ j ∈ Finset.univ.image κ, embedStress κ ω (κ r) j • (p (κ r) - p j) := by
              refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
              refine huniv j ?_
              rintro ⟨s, rfl⟩
              exact hj (Finset.mem_image_of_mem κ (Finset.mem_univ s))
          _ = ∑ s : Fin k, embedStress κ ω (κ r) (κ s) • (p (κ r) - p (κ s)) :=
              Finset.sum_image fun a _ b _ hab ↦ κ.injective hab
          _ = ∑ s : Fin k, ω r s • (p (κ r) - p (κ s)) :=
              Finset.sum_congr rfl fun s _ ↦ by rw [embedStress_apply_image]
      rw [heq_sum]
      exact hω.2 r
    · exact Finset.sum_eq_zero fun j _ ↦ by
        rw [embedStress_eq_zero_of_not_mem κ ω (Or.inl hi), zero_smul]

private lemma posSemidef_stressMatrix_embedStress {k n : ℕ} (κ : Fin k ↪ Fin n)
    {ω : Fin k → Fin k → ℝ} (hω : IsFrameworkStress (⊤ : SimpleGraph (Fin k)) ω)
    (hpsd : (stressMatrix ω).PosSemidef) :
    (stressMatrix (embedStress κ ω)).PosSemidef := by
  have hsym : ∀ i j : Fin n, embedStress κ ω i j = embedStress κ ω j i :=
    embedStress_symm κ hω.symm
  have hdiag : ∀ i : Fin n, embedStress κ ω i i = 0 := fun i ↦ by
    dsimp [embedStress]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs with hrs
    · have heq : r = s := κ.injective (hrs.1.trans hrs.2.symm)
      subst heq; exact hω.diag_eq_zero r
    · rfl
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_stressMatrix_of_symm hsym, fun x ↦ ?_⟩
  rw [star_trivial, dotProduct_stressMatrix_mulVec hsym hdiag x]
  have hsum_eq : ∑ i : Fin n, ∑ j : Fin n, embedStress κ ω i j * (x i - x j) ^ 2 =
      ∑ r : Fin k, ∑ s : Fin k, ω r s * (x (κ r) - x (κ s)) ^ 2 := by
    dsimp [embedStress]
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin k, ∑ s : Fin k,
          (if κ r = i ∧ κ s = j then ω r s * (x i - x j) ^ 2 else 0)
        = ∑ i : Fin n, ∑ r : Fin k, ∑ j : Fin n, ∑ s : Fin k,
            (if κ r = i ∧ κ s = j then ω r s * (x i - x j) ^ 2 else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r : Fin k, ∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin k,
            (if κ r = i ∧ κ s = j then ω r s * (x i - x j) ^ 2 else 0) :=
          Finset.sum_comm
      _ = ∑ r : Fin k, ∑ i : Fin n, ∑ s : Fin k, ∑ j : Fin n,
            (if κ r = i ∧ κ s = j then ω r s * (x i - x j) ^ 2 else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r : Fin k, ∑ s : Fin k, ∑ i : Fin n, ∑ j : Fin n,
            (if κ r = i ∧ κ s = j then ω r s * (x i - x j) ^ 2 else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r : Fin k, ∑ s : Fin k, ω r s * (x (κ r) - x (κ s)) ^ 2 := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_eq_single (κ r) _ (by simp)]
          · rw [Finset.sum_eq_single (κ s) _ (by simp)]
            · simp
            · intro j _ hj; simp [hj.symm]
          · intro i _ hi
            exact Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm]
  have hle : 0 ≤ (x ∘ κ) ⬝ᵥ (stressMatrix ω *ᵥ (x ∘ κ)) := by
    simpa using hpsd.dotProduct_mulVec_nonneg (x ∘ κ)
  rw [hω.dotProduct_stressMatrix_mulVec (x ∘ κ)] at hle
  simp only [Function.comp_apply] at hle
  rw [← hsum_eq] at hle
  exact hle

private def polyFidx (n : ℕ) [NeZero n] (k : ℕ) : Fin n :=
  if hk : k < n then ⟨k, hk⟩ else 0

private lemma polyFidx_val {n : ℕ} [NeZero n] {k : ℕ} (hk : k < n) :
    (polyFidx n k).val = k := by
  simp [polyFidx, hk]

private lemma polyFidx_lt {n : ℕ} [NeZero n] {a b : ℕ} (hab : a < b) (hbn : b < n) :
    polyFidx n a < polyFidx n b := by
  change (polyFidx n a).val < (polyFidx n b).val
  rw [polyFidx_val (by omega), polyFidx_val hbn]
  exact hab

private lemma polyFidx_of_val {n : ℕ} [NeZero n] (i : Fin n) : polyFidx n i.val = i := by
  ext; rw [polyFidx_val i.isLt]

private noncomputable def polyTriArea {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (a b c : Fin n) : ℝ :=
  stdPlaneOrientation.areaForm (poly b - poly a) (poly c - poly a)

private lemma polyTriArea_nat_pos {n : ℕ} [NeZero n] {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) {a b c : ℕ}
    (hab : a < b) (hbc : b < c) (hcn : c < n) :
    0 < polyTriArea poly (polyFidx n a) (polyFidx n b) (polyFidx n c) :=
  areaForm_sub_pos_of_lt hconv (polyFidx_lt hab (by omega)) (polyFidx_lt hbc hcn)

private lemma polyTriArea_grassmann_plucker {n : ℕ} [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    {m : ℕ} (hm3 : 3 ≤ m) (hm1 : m + 1 < n) :
    polyTriArea poly (polyFidx n 1) (polyFidx n (m - 1)) (polyFidx n m) *
        polyTriArea poly (polyFidx n 0) (polyFidx n m) (polyFidx n (m + 1)) <
      polyTriArea poly (polyFidx n 0) (polyFidx n (m - 1)) (polyFidx n m) *
        polyTriArea poly (polyFidx n 1) (polyFidx n m) (polyFidx n (m + 1)) := by
  let x := poly (polyFidx n 0)
  let y := poly (polyFidx n 1)
  let a := poly (polyFidx n (m - 1))
  let b := poly (polyFidx n m)
  let c := poly (polyFidx n (m + 1))
  have hx_left : polyTriArea poly (polyFidx n 0) (polyFidx n (m - 1)) (polyFidx n m) =
      stdPlaneOrientation.areaForm (b - a) (x - b) := by
    simp only [polyTriArea, x, a, b, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
  have hx_right : polyTriArea poly (polyFidx n 0) (polyFidx n m) (polyFidx n (m + 1)) =
      stdPlaneOrientation.areaForm (c - b) (x - b) := by
    simp only [polyTriArea, x, b, c, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
  have hy_left : polyTriArea poly (polyFidx n 1) (polyFidx n (m - 1)) (polyFidx n m) =
      stdPlaneOrientation.areaForm (b - a) (y - b) := by
    simp only [polyTriArea, y, a, b, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
  have hy_right : polyTriArea poly (polyFidx n 1) (polyFidx n m) (polyFidx n (m + 1)) =
      stdPlaneOrientation.areaForm (c - b) (y - b) := by
    simp only [polyTriArea, y, b, c, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
  have hbc_eq : polyTriArea poly (polyFidx n (m - 1)) (polyFidx n m) (polyFidx n (m + 1)) =
      stdPlaneOrientation.areaForm (b - a) (c - b) := by
    simp only [polyTriArea, a, b, c, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
  have hxy_eq : polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n m) =
      stdPlaneOrientation.areaForm (x - b) (y - b) := by
    simp only [polyTriArea, x, y, b, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
  have hid := grassmann_plucker_areaForm (b - a) (c - b) (x - b) (y - b)
  rw [← hx_left, ← hy_right, ← hx_right, ← hy_left, ← hbc_eq, ← hxy_eq] at hid
  have hpos1 := polyTriArea_nat_pos hconv (a := m - 1) (b := m) (c := m + 1)
    (by omega) (by omega) hm1
  have hpos2 := polyTriArea_nat_pos hconv (a := 0) (b := 1) (c := m)
    (by omega) (by omega) (by omega)
  linarith [mul_pos hpos1 hpos2]

private noncomputable def polyStepWeight {n : ℕ} [NeZero n]
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    if 3 ≤ k ∧ k + 1 < n then
      polyStepWeight poly k *
        (polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n (k - 1)) /
          polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n (k + 1))) *
        ((polyTriArea poly (polyFidx n 1) (polyFidx n (k - 1)) (polyFidx n k) /
            polyTriArea poly (polyFidx n 1) (polyFidx n k) (polyFidx n (k + 1)) +
          polyTriArea poly (polyFidx n 0) (polyFidx n (k - 1)) (polyFidx n k) /
            polyTriArea poly (polyFidx n 0) (polyFidx n k) (polyFidx n (k + 1))) / 2)
    else 1

private lemma polyStepWeight_pos {n : ℕ} [NeZero n] {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (k : ℕ) :
    0 < polyStepWeight poly k := by
  induction k with
  | zero => simp [polyStepWeight]
  | succ k ih =>
    rw [polyStepWeight]
    split_ifs with hk
    · have h1 := polyTriArea_nat_pos hconv (a := 0) (b := 1) (c := k - 1)
        (by omega) (by omega) (by omega)
      have h2 := polyTriArea_nat_pos hconv (a := 0) (b := 1) (c := k + 1)
        (by omega) (by omega) hk.2
      have h3 := polyTriArea_nat_pos hconv (a := 1) (b := k - 1) (c := k)
        (by omega) (by omega) (by omega)
      have h4 := polyTriArea_nat_pos hconv (a := 1) (b := k) (c := k + 1)
        (by omega) (by omega) hk.2
      have h5 := polyTriArea_nat_pos hconv (a := 0) (b := k - 1) (c := k)
        (by omega) (by omega) (by omega)
      have h6 := polyTriArea_nat_pos hconv (a := 0) (b := k) (c := k + 1)
        (by omega) (by omega) hk.2
      positivity
    · norm_num

private lemma polyStepWeight_bounds {n : ℕ} [NeZero n]
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    {m : ℕ} (hm3 : 3 ≤ m) (hm1 : m + 1 < n) :
    polyStepWeight poly m *
        polyTriArea poly (polyFidx n 1) (polyFidx n (m - 1)) (polyFidx n m) *
        polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n (m - 1)) <
      polyStepWeight poly (m + 1) *
        polyTriArea poly (polyFidx n 1) (polyFidx n m) (polyFidx n (m + 1)) *
        polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n (m + 1)) ∧
    polyStepWeight poly (m + 1) *
        polyTriArea poly (polyFidx n 0) (polyFidx n m) (polyFidx n (m + 1)) *
        polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n (m + 1)) <
      polyStepWeight poly m *
        polyTriArea poly (polyFidx n 0) (polyFidx n (m - 1)) (polyFidx n m) *
        polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n (m - 1)) := by
  have hcm := polyStepWeight_pos hconv m
  have h01m1 := polyTriArea_nat_pos hconv (a := 0) (b := 1) (c := m - 1)
    (by omega) (by omega) (by omega)
  have h01m1p := polyTriArea_nat_pos hconv (a := 0) (b := 1) (c := m + 1)
    (by omega) (by omega) hm1
  have h1mm1 := polyTriArea_nat_pos hconv (a := 1) (b := m - 1) (c := m)
    (by omega) (by omega) (by omega)
  have h1mp := polyTriArea_nat_pos hconv (a := 1) (b := m) (c := m + 1)
    (by omega) (by omega) hm1
  have h0mm1 := polyTriArea_nat_pos hconv (a := 0) (b := m - 1) (c := m)
    (by omega) (by omega) (by omega)
  have h0mp := polyTriArea_nat_pos hconv (a := 0) (b := m) (c := m + 1)
    (by omega) (by omega) hm1
  set r1 := polyTriArea poly (polyFidx n 1) (polyFidx n (m - 1)) (polyFidx n m) /
    polyTriArea poly (polyFidx n 1) (polyFidx n m) (polyFidx n (m + 1))
  set r2 := polyTriArea poly (polyFidx n 0) (polyFidx n (m - 1)) (polyFidx n m) /
    polyTriArea poly (polyFidx n 0) (polyFidx n m) (polyFidx n (m + 1))
  have hratio : r1 < r2 :=
    (div_lt_div_iff₀ h1mp h0mp).mpr (polyTriArea_grassmann_plucker hconv hm3 hm1)
  have hdef : polyStepWeight poly (m + 1) =
      polyStepWeight poly m *
        (polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n (m - 1)) /
          polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n (m + 1))) *
        ((r1 + r2) / 2) := by
    rw [polyStepWeight]
    split_ifs with hcond
    · rfl
    · exact (hcond ⟨hm3, hm1⟩).elim
  have hcoef_pos : 0 < polyStepWeight poly m *
      (polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n (m - 1)) /
        polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n (m + 1))) := by positivity
  constructor
  · have hl : polyStepWeight poly m *
          (polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n (m - 1)) /
            polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n (m + 1))) *
          r1 * polyTriArea poly (polyFidx n 1) (polyFidx n m) (polyFidx n (m + 1)) *
          polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n (m + 1)) =
        polyStepWeight poly m *
          polyTriArea poly (polyFidx n 1) (polyFidx n (m - 1)) (polyFidx n m) *
          polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n (m - 1)) := by
      dsimp [r1]; field_simp
    rw [← hl, hdef]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
      (by linarith) hcoef_pos) h1mp) h01m1p
  · have hu : polyStepWeight poly m *
          (polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n (m - 1)) /
            polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n (m + 1))) *
          r2 * polyTriArea poly (polyFidx n 0) (polyFidx n m) (polyFidx n (m + 1)) *
          polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n (m + 1)) =
        polyStepWeight poly m *
          polyTriArea poly (polyFidx n 0) (polyFidx n (m - 1)) (polyFidx n m) *
          polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n (m - 1)) := by
      dsimp [r2]; field_simp
    rw [← hu, hdef]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
      (by linarith) hcoef_pos) h0mp) h01m1p

private def polyQuadEmb (n : ℕ) [NeZero n] (hn4 : 4 ≤ n) (k : ℕ) : Fin 4 ↪ Fin n :=
  if hk : 3 ≤ k ∧ k < n then
    ⟨![polyFidx n 0, polyFidx n 1, polyFidx n (k - 1), polyFidx n k], fun r s hrs ↦ by
      fin_cases r <;> fin_cases s <;>
        first
        | exact rfl
        | (dsimp at hrs
           have hv := congrArg Fin.val hrs
           rw [polyFidx_val (by omega), polyFidx_val (by omega)] at hv
           omega)⟩
  else ⟨![0, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩], fun r s hrs ↦ by
    fin_cases r <;> fin_cases s <;>
      first
      | exact rfl
      | (dsimp at hrs
         have hv := congrArg Fin.val hrs
         simp only [Fin.val_zero] at hv
         omega)⟩

private lemma polyQuadEmb_zero {n : ℕ} [NeZero n] (hn4 : 4 ≤ n) {k : ℕ} (hk3 : 3 ≤ k)
    (hkn : k < n) : polyQuadEmb n hn4 k 0 = polyFidx n 0 := by
  dsimp [polyQuadEmb]; split_ifs with hk; · rfl
  · exact (hk ⟨hk3, hkn⟩).elim

private lemma polyQuadEmb_one {n : ℕ} [NeZero n] (hn4 : 4 ≤ n) {k : ℕ} (hk3 : 3 ≤ k)
    (hkn : k < n) : polyQuadEmb n hn4 k 1 = polyFidx n 1 := by
  dsimp [polyQuadEmb]; split_ifs with hk; · rfl
  · exact (hk ⟨hk3, hkn⟩).elim

private lemma polyQuadEmb_two {n : ℕ} [NeZero n] (hn4 : 4 ≤ n) {k : ℕ} (hk3 : 3 ≤ k)
    (hkn : k < n) : polyQuadEmb n hn4 k 2 = polyFidx n (k - 1) := by
  dsimp [polyQuadEmb]; split_ifs with hk; · rfl
  · exact (hk ⟨hk3, hkn⟩).elim

private lemma polyQuadEmb_three {n : ℕ} [NeZero n] (hn4 : 4 ≤ n) {k : ℕ} (hk3 : 3 ≤ k)
    (hkn : k < n) : polyQuadEmb n hn4 k 3 = polyFidx n k := by
  dsimp [polyQuadEmb]; split_ifs with hk; · rfl
  · exact (hk ⟨hk3, hkn⟩).elim

private noncomputable def polyQuadK4 {n : ℕ} [NeZero n]
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (k : ℕ) : Fin 4 → Fin 4 → ℝ :=
  quadK4Stress (poly (polyFidx n 0)) (poly (polyFidx n 1))
    (poly (polyFidx n (k - 1))) (poly (polyFidx n k))

private noncomputable def polyStepTerm {n : ℕ} [NeZero n] (hn4 : 4 ≤ n)
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (k : ℕ) : Fin n → Fin n → ℝ :=
  polyStepWeight poly k • embedStress (polyQuadEmb n hn4 k) (polyQuadK4 poly k)

private noncomputable def polyPsdStress {n : ℕ} [NeZero n] (hn4 : 4 ≤ n)
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) : Fin n → Fin n → ℝ :=
  ∑ k ∈ Finset.Ico 3 n, polyStepTerm hn4 poly k

private lemma polyQuadK4_01 {n : ℕ} [NeZero n] (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (k : ℕ) :
    polyQuadK4 poly k 0 1 =
      polyTriArea poly (polyFidx n 1) (polyFidx n (k - 1)) (polyFidx n k) *
        polyTriArea poly (polyFidx n 0) (polyFidx n (k - 1)) (polyFidx n k) := by
  simp only [polyQuadK4, quadK4Stress_apply, Fin.reduceEq, ↓reduceIte, quadK4StressVec_zero,
    quadK4StressVec_one, polyTriArea, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
  ring

private lemma polyQuadK4_12 {n : ℕ} [NeZero n] (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (k : ℕ) :
    polyQuadK4 poly k 1 2 =
      polyTriArea poly (polyFidx n 0) (polyFidx n (k - 1)) (polyFidx n k) *
        polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n k) := by
  simp only [polyQuadK4, quadK4Stress_apply, Fin.reduceEq, ↓reduceIte, quadK4StressVec_one,
    quadK4StressVec_two, polyTriArea, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
  ring

private lemma polyQuadK4_23 {n : ℕ} [NeZero n] (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (k : ℕ) :
    polyQuadK4 poly k 2 3 =
      polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n k) *
        polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n (k - 1)) := by
  simp only [polyQuadK4, quadK4Stress_apply, Fin.reduceEq, ↓reduceIte, quadK4StressVec_two,
    quadK4StressVec_three, polyTriArea, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
  ring

private lemma polyQuadK4_03 {n : ℕ} [NeZero n] (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (k : ℕ) :
    polyQuadK4 poly k 0 3 =
      polyTriArea poly (polyFidx n 1) (polyFidx n (k - 1)) (polyFidx n k) *
        polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n (k - 1)) := by
  simp only [polyQuadK4, quadK4Stress_apply, Fin.reduceEq, ↓reduceIte, quadK4StressVec_zero,
    quadK4StressVec_three, polyTriArea, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
  ring

private lemma polyQuadK4_02 {n : ℕ} [NeZero n] (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (k : ℕ) :
    polyQuadK4 poly k 0 2 =
      -(polyTriArea poly (polyFidx n 1) (polyFidx n (k - 1)) (polyFidx n k) *
        polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n k)) := by
  simp only [polyQuadK4, quadK4Stress_apply, Fin.reduceEq, ↓reduceIte, quadK4StressVec_zero,
    quadK4StressVec_two, polyTriArea, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
  ring

private lemma polyQuadK4_13 {n : ℕ} [NeZero n] (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (k : ℕ) :
    polyQuadK4 poly k 1 3 =
      -(polyTriArea poly (polyFidx n 0) (polyFidx n (k - 1)) (polyFidx n k) *
        polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n (k - 1))) := by
  simp only [polyQuadK4, quadK4Stress_apply, Fin.reduceEq, ↓reduceIte, quadK4StressVec_one,
    quadK4StressVec_three, polyTriArea, stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]
  ring

private lemma polyStepTerm_eq_zero {n : ℕ} [NeZero n] (hn4 : 4 ≤ n)
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) {k : ℕ} {i j : Fin n}
    (hk3 : 3 ≤ k) (hkn : k < n)
    (hnot : i.val ≠ 0 ∧ i.val ≠ 1 ∧ i.val ≠ k - 1 ∧ i.val ≠ k ∨
      j.val ≠ 0 ∧ j.val ≠ 1 ∧ j.val ≠ k - 1 ∧ j.val ≠ k) :
    polyStepTerm hn4 poly k i j = 0 := by
  have hrange : i ∉ Set.range (polyQuadEmb n hn4 k) ∨
      j ∉ Set.range (polyQuadEmb n hn4 k) := by
    rcases hnot with hi | hj
    · left; rintro ⟨r, rfl⟩
      fin_cases r <;> dsimp at hi
      · rw [polyQuadEmb_zero hn4 hk3 hkn, polyFidx_val (by omega)] at hi; omega
      · rw [polyQuadEmb_one hn4 hk3 hkn, polyFidx_val (by omega)] at hi; omega
      · rw [polyQuadEmb_two hn4 hk3 hkn, polyFidx_val (by omega)] at hi; omega
      · rw [polyQuadEmb_three hn4 hk3 hkn, polyFidx_val hkn] at hi; omega
    · right; rintro ⟨r, rfl⟩
      fin_cases r <;> dsimp at hj
      · rw [polyQuadEmb_zero hn4 hk3 hkn, polyFidx_val (by omega)] at hj; omega
      · rw [polyQuadEmb_one hn4 hk3 hkn, polyFidx_val (by omega)] at hj; omega
      · rw [polyQuadEmb_two hn4 hk3 hkn, polyFidx_val (by omega)] at hj; omega
      · rw [polyQuadEmb_three hn4 hk3 hkn, polyFidx_val hkn] at hj; omega
  dsimp [polyStepTerm]
  rw [embedStress_eq_zero_of_not_mem (polyQuadEmb n hn4 k) (polyQuadK4 poly k) hrange, mul_zero]

private lemma polyStepTerm_apply_image {n : ℕ} [NeZero n] (hn4 : 4 ≤ n)
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (k : ℕ) (r s : Fin 4) :
    polyStepTerm hn4 poly k (polyQuadEmb n hn4 k r) (polyQuadEmb n hn4 k s) =
      polyStepWeight poly k * polyQuadK4 poly k r s := by
  dsimp [polyStepTerm]
  rw [embedStress_apply_image]

private lemma polyPsdStress_isEquilibrium {n : ℕ} [NeZero n] (hn4 : 4 ≤ n)
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    IsEquilibriumStress (⊤ : SimpleGraph (Fin n)) (fun i ↦ poly i) (polyPsdStress hn4 poly) := by
  have hterm_eq : ∀ k ∈ Finset.Ico 3 n,
      IsEquilibriumStress (⊤ : SimpleGraph (Fin n)) (fun i ↦ poly i)
        (polyStepTerm hn4 poly k) := fun k hk ↦ by
    have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkn : k < n := (Finset.mem_Ico.mp hk).2
    have hinj : (fun r ↦ poly (polyQuadEmb n hn4 k r)) =
        ![poly (polyFidx n 0), poly (polyFidx n 1),
          poly (polyFidx n (k - 1)), poly (polyFidx n k)] := by
      funext r
      fin_cases r
      · change poly (polyQuadEmb n hn4 k 0) = poly (polyFidx n 0)
        rw [polyQuadEmb_zero hn4 hk3 hkn]
      · change poly (polyQuadEmb n hn4 k 1) = poly (polyFidx n 1)
        rw [polyQuadEmb_one hn4 hk3 hkn]
      · change poly (polyQuadEmb n hn4 k 2) = poly (polyFidx n (k - 1))
        rw [polyQuadEmb_two hn4 hk3 hkn]
      · change poly (polyQuadEmb n hn4 k 3) = poly (polyFidx n k)
        rw [polyQuadEmb_three hn4 hk3 hkn]
    have hemb : IsEquilibriumStress (⊤ : SimpleGraph (Fin n)) (fun i ↦ poly i)
        (embedStress (polyQuadEmb n hn4 k) (polyQuadK4 poly k)) := by
      refine isEquilibriumStress_embedStress (polyQuadEmb n hn4 k) ?_
      rw [hinj]
      exact isEquilibriumStress_quadK4Stress _ _ _ _
    refine ⟨⟨fun i j ↦ by simp [polyStepTerm, hemb.1.symm i j],
      fun i j hnot ↦ by simp [polyStepTerm, hemb.1.eq_zero_of_not_adj hnot]⟩, fun i ↦ ?_⟩
    simp only [polyStepTerm, Pi.smul_apply, smul_eq_mul]
    simp_rw [← smul_smul, ← Finset.smul_sum, hemb.2 i, smul_zero]
  refine ⟨⟨fun i j ↦ ?_, fun i j hnot ↦ ?_⟩, fun i ↦ ?_⟩
  · simp only [polyPsdStress, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k hk ↦ (hterm_eq k hk).1.symm i j
  · simp only [polyPsdStress, Finset.sum_apply]
    exact Finset.sum_eq_zero fun k hk ↦ (hterm_eq k hk).1.eq_zero_of_not_adj hnot
  · simp only [polyPsdStress, Finset.sum_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k hk ↦ (hterm_eq k hk).2 i

private lemma polyPsdStress_posSemidef {n : ℕ} [NeZero n] (hn4 : 4 ≤ n)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) :
    (stressMatrix (polyPsdStress hn4 poly)).PosSemidef := by
  have hlin : stressMatrix (polyPsdStress hn4 poly) =
      ∑ k ∈ Finset.Ico 3 n, polyStepWeight poly k •
        stressMatrix (embedStress (polyQuadEmb n hn4 k) (polyQuadK4 poly k)) := by
    change stressMatrixLinearMap (Fin n) (∑ k ∈ Finset.Ico 3 n, polyStepTerm hn4 poly k) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      dsimp [polyStepTerm]
      rw [stressMatrix_smul]
  rw [hlin]
  refine Finset.sum_induction _ (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun k _ ↦ ?_
  have hpsd_emb : (stressMatrix (embedStress (polyQuadEmb n hn4 k)
      (polyQuadK4 poly k))).PosSemidef :=
    posSemidef_stressMatrix_embedStress (polyQuadEmb n hn4 k)
      (isEquilibriumStress_quadK4Stress _ _ _ _).1
      (posSemidef_stressMatrix_quadK4Stress _ _ _ _)
  exact hpsd_emb.smul (polyStepWeight_pos hconv k).le

private lemma polyPsdStress_bdy_pos {n : ℕ} [NeZero n] (hn4 : 4 ≤ n)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (i : Fin n) :
    0 < polyPsdStress hn4 poly i (finRotate n i) := by
  have hpos_01 : 0 < polyPsdStress hn4 poly (polyFidx n 0) (polyFidx n 1) := by
    have hnonneg : ∀ k ∈ Finset.Ico 3 n,
        0 ≤ polyStepTerm hn4 poly k (polyFidx n 0) (polyFidx n 1) := fun k hk ↦ by
      have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkn : k < n := (Finset.mem_Ico.mp hk).2
      rw [← polyQuadEmb_zero hn4 hk3 hkn, ← polyQuadEmb_one hn4 hk3 hkn,
        polyStepTerm_apply_image, polyQuadK4_01]
      have h1 := polyTriArea_nat_pos hconv (a := 1) (b := k - 1) (c := k)
        (by omega) (by omega) hkn
      have h2 := polyTriArea_nat_pos hconv (a := 0) (b := k - 1) (c := k)
        (by omega) (by omega) hkn
      exact mul_nonneg (polyStepWeight_pos hconv k).le (mul_pos h1 h2).le
    have h3_mem : 3 ∈ Finset.Ico 3 n := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have h3_pos : 0 < polyStepTerm hn4 poly 3 (polyFidx n 0) (polyFidx n 1) := by
      rw [← polyQuadEmb_zero hn4 le_rfl (by omega), ← polyQuadEmb_one hn4 le_rfl (by omega),
        polyStepTerm_apply_image, polyQuadK4_01]
      have h1 := polyTriArea_nat_pos hconv (a := 1) (b := 2) (c := 3)
        (by omega) (by omega) (by omega)
      have h2 := polyTriArea_nat_pos hconv (a := 0) (b := 2) (c := 3)
        (by omega) (by omega) (by omega)
      exact mul_pos (polyStepWeight_pos hconv 3) (mul_pos h1 h2)
    have hsum_ge : polyStepTerm hn4 poly 3 (polyFidx n 0) (polyFidx n 1) ≤
        polyPsdStress hn4 poly (polyFidx n 0) (polyFidx n 1) := by
      dsimp [polyPsdStress]; simp only [Finset.sum_apply]
      exact Finset.single_le_sum hnonneg h3_mem
    linarith
  have hpos_step : ∀ m : ℕ, 1 ≤ m → m + 1 < n →
      0 < polyPsdStress hn4 poly (polyFidx n m) (polyFidx n (m + 1)) := by
    intro m hm1 hm1_lt
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · have heq : polyPsdStress hn4 poly (polyFidx n 1) (polyFidx n 2) =
          polyStepTerm hn4 poly 3 (polyFidx n 1) (polyFidx n 2) := by
        dsimp [polyPsdStress]; simp only [Finset.sum_apply]
        refine Finset.sum_eq_single 3 (fun k hk hk3 ↦ ?_) (fun hnot ↦ ?_)
        · have hk_ge : 3 ≤ k := (Finset.mem_Ico.mp hk).1
          have hk_lt : k < n := (Finset.mem_Ico.mp hk).2
          refine polyStepTerm_eq_zero hn4 poly hk_ge hk_lt (Or.inr ⟨?_, ?_, ?_, ?_⟩) <;>
            rw [polyFidx_val (by omega)] <;> omega
        · exact (hnot (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)).elim
      rw [heq, ← polyQuadEmb_one hn4 le_rfl (by omega), ← polyQuadEmb_two hn4 le_rfl (by omega),
        polyStepTerm_apply_image, polyQuadK4_12]
      have h1 := polyTriArea_nat_pos hconv (a := 0) (b := 2) (c := 3)
        (by omega) (by omega) (by omega)
      have h2 := polyTriArea_nat_pos hconv (a := 0) (b := 1) (c := 3)
        (by omega) (by omega) (by omega)
      exact mul_pos (polyStepWeight_pos hconv 3) (mul_pos h1 h2)
    · have heq : polyPsdStress hn4 poly (polyFidx n m) (polyFidx n (m + 1)) =
          polyStepTerm hn4 poly (m + 1) (polyFidx n m) (polyFidx n (m + 1)) := by
        dsimp [polyPsdStress]; simp only [Finset.sum_apply]
        refine Finset.sum_eq_single (m + 1) (fun k hk hkm ↦ ?_) (fun hnot ↦ ?_)
        · have hk_ge : 3 ≤ k := (Finset.mem_Ico.mp hk).1
          have hk_lt : k < n := (Finset.mem_Ico.mp hk).2
          by_cases hk_eq : k = m
          · subst hk_eq
            refine polyStepTerm_eq_zero hn4 poly hk_ge hk_lt (Or.inr ⟨?_, ?_, ?_, ?_⟩) <;>
              rw [polyFidx_val hm1_lt] <;> omega
          · refine polyStepTerm_eq_zero hn4 poly hk_ge hk_lt (Or.inl ⟨?_, ?_, ?_, ?_⟩) <;>
              rw [polyFidx_val (by omega)] <;> omega
        · exact (hnot (Finset.mem_Ico.mpr ⟨by omega, hm1_lt⟩)).elim
      rw [heq, show polyFidx n m = polyFidx n ((m + 1) - 1) by rw [Nat.add_sub_cancel],
        ← polyQuadEmb_two hn4 (by omega : 3 ≤ m + 1) hm1_lt,
        ← polyQuadEmb_three hn4 (by omega : 3 ≤ m + 1) hm1_lt,
        polyStepTerm_apply_image, polyQuadK4_23]
      have h1 := polyTriArea_nat_pos hconv (a := 0) (b := 1) (c := m + 1)
        (by omega) (by omega) hm1_lt
      have h2 := polyTriArea_nat_pos hconv (a := 0) (b := 1) (c := m + 1 - 1)
        (by omega) (by omega) (by omega)
      exact mul_pos (polyStepWeight_pos hconv (m + 1)) (mul_pos h1 h2)
  have hpos_wrap : 0 < polyPsdStress hn4 poly (polyFidx n (n - 1)) (polyFidx n 0) := by
    rw [(polyPsdStress_isEquilibrium hn4 poly).1.symm]
    have heq : polyPsdStress hn4 poly (polyFidx n 0) (polyFidx n (n - 1)) =
        polyStepTerm hn4 poly (n - 1) (polyFidx n 0) (polyFidx n (n - 1)) := by
      dsimp [polyPsdStress]; simp only [Finset.sum_apply]
      refine Finset.sum_eq_single (n - 1) (fun k hk hkn1 ↦ ?_) (fun hnot ↦ ?_)
      · have hk_ge : 3 ≤ k := (Finset.mem_Ico.mp hk).1
        have hk_lt : k < n := (Finset.mem_Ico.mp hk).2
        refine polyStepTerm_eq_zero hn4 poly hk_ge hk_lt (Or.inr ⟨?_, ?_, ?_, ?_⟩) <;>
          rw [polyFidx_val (by omega)] <;> omega
      · exact (hnot (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).elim
    rw [heq, ← polyQuadEmb_zero hn4 (by omega : 3 ≤ n - 1) (by omega : n - 1 < n),
      ← polyQuadEmb_three hn4 (by omega : 3 ≤ n - 1) (by omega : n - 1 < n),
      polyStepTerm_apply_image, polyQuadK4_03]
    have h1 := polyTriArea_nat_pos hconv (a := 1) (b := n - 1 - 1) (c := n - 1)
      (by omega) (by omega) (by omega)
    have h2 := polyTriArea_nat_pos hconv (a := 0) (b := 1) (c := n - 1 - 1)
      (by omega) (by omega) (by omega)
    exact mul_pos (polyStepWeight_pos hconv (n - 1)) (mul_pos h1 h2)
  have hval1_fin : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  by_cases hlast : i.val = n - 1
  · have hi_eq : i = polyFidx n (n - 1) := by rw [← hlast, polyFidx_of_val]
    have hrot : finRotate n i = polyFidx n 0 := by
      ext
      rw [finRotate_apply, Fin.val_add, hlast, hval1_fin, Nat.sub_add_cancel (by omega),
        Nat.mod_self, polyFidx_val (by omega)]
    rw [hrot]; nth_rw 1 [hi_eq]; exact hpos_wrap
  · have hi_lt : i.val + 1 < n := by omega
    have hi_eq : i = polyFidx n i.val := (polyFidx_of_val i).symm
    have hrot : finRotate n i = polyFidx n (i.val + 1) := by
      ext; rw [Fin.coe_finRotate_of_add_one_lt hi_lt, polyFidx_val hi_lt]
    rw [hrot]; nth_rw 1 [hi_eq]
    rcases Nat.eq_zero_or_pos i.val with h0 | hpos
    · simp only [h0]; exact hpos_01
    · exact hpos_step i.val hpos hi_lt

private lemma polyPsdStress_nonbdy_nonpos_of_lt {n : ℕ} [NeZero n] (hn4 : 4 ≤ n)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    {i j : Fin n} (hij : i < j) (hj_rot : j ≠ finRotate n i) (hi_rot : finRotate n j ≠ i) :
    polyPsdStress hn4 poly i j ≤ 0 := by
  have hij_val : i.val < j.val := hij
  have hval1_fin : (1 : Fin n).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hnot_step : j.val ≠ i.val + 1 := fun heq ↦ hj_rot (by
    ext; rw [Fin.coe_finRotate_of_add_one_lt (by omega)]; exact heq)
  have hnot_wrap : ¬ (i.val = 0 ∧ j.val = n - 1) := fun ⟨h0, hlast⟩ ↦ hi_rot (by
    ext
    rw [finRotate_apply, Fin.val_add, hlast, hval1_fin, Nat.sub_add_cancel (by omega),
      Nat.mod_self, h0])
  rw [← polyFidx_of_val i, ← polyFidx_of_val j]
  rcases Nat.eq_zero_or_pos i.val with hi0 | hi1
  · rw [hi0]
    have hj2 : 2 ≤ j.val := by omega
    have hj_le : j.val ≤ n - 2 := by
      by_contra hgt
      exact hnot_wrap ⟨hi0, by have := j.isLt; omega⟩
    rcases eq_or_lt_of_le hj2 with hj2_eq | hj3
    · rw [← hj2_eq]
      have heq : polyPsdStress hn4 poly (polyFidx n 0) (polyFidx n 2) =
          polyStepTerm hn4 poly 3 (polyFidx n 0) (polyFidx n 2) := by
        dsimp [polyPsdStress]; simp only [Finset.sum_apply]
        refine Finset.sum_eq_single 3 (fun k hk hk3 ↦ ?_) (fun hnot ↦ ?_)
        · have hk_ge : 3 ≤ k := (Finset.mem_Ico.mp hk).1
          have hk_lt : k < n := (Finset.mem_Ico.mp hk).2
          refine polyStepTerm_eq_zero hn4 poly hk_ge hk_lt (Or.inr ⟨?_, ?_, ?_, ?_⟩) <;>
            rw [polyFidx_val (by omega)] <;> omega
        · exact (hnot (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)).elim
      rw [heq, ← polyQuadEmb_zero hn4 le_rfl (by omega), ← polyQuadEmb_two hn4 le_rfl (by omega),
        polyStepTerm_apply_image, polyQuadK4_02]
      have h1 := polyTriArea_nat_pos hconv (a := 1) (b := 2) (c := 3)
        (by omega) (by omega) (by omega)
      have h2 := polyTriArea_nat_pos hconv (a := 0) (b := 1) (c := 3)
        (by omega) (by omega) (by omega)
      nlinarith [polyStepWeight_pos hconv 3, mul_pos h1 h2]
    · set m := j.val
      have hm3 : 3 ≤ m := hj3
      have hm1 : m + 1 < n := by omega
      have heq : polyPsdStress hn4 poly (polyFidx n 0) (polyFidx n m) =
          polyStepTerm hn4 poly m (polyFidx n 0) (polyFidx n m) +
            polyStepTerm hn4 poly (m + 1) (polyFidx n 0) (polyFidx n m) := by
        have hpair : ({m, m + 1} : Finset ℕ) ⊆ Finset.Ico 3 n := fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        dsimp [polyPsdStress]; simp only [Finset.sum_apply]
        rw [← Finset.sum_subset hpair fun k hk hk_not ↦ ?_]
        · rw [Finset.sum_pair (by omega)]
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
          have hk_ge : 3 ≤ k := (Finset.mem_Ico.mp hk).1
          have hk_lt : k < n := (Finset.mem_Ico.mp hk).2
          refine polyStepTerm_eq_zero hn4 poly hk_ge hk_lt (Or.inr ⟨?_, ?_, ?_, ?_⟩) <;>
            rw [polyFidx_val (by omega)] <;> omega
      have ht1 : polyStepTerm hn4 poly m (polyFidx n 0) (polyFidx n m) =
          polyStepWeight poly m *
            (polyTriArea poly (polyFidx n 1) (polyFidx n (m - 1)) (polyFidx n m) *
              polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n (m - 1))) := by
        calc polyStepTerm hn4 poly m (polyFidx n 0) (polyFidx n m)
            = polyStepTerm hn4 poly m (polyQuadEmb n hn4 m 0) (polyQuadEmb n hn4 m 3) := by
              rw [polyQuadEmb_zero hn4 (by omega : 3 ≤ m) (by omega : m < n),
                polyQuadEmb_three hn4 (by omega : 3 ≤ m) (by omega : m < n)]
          _ = polyStepWeight poly m * polyQuadK4 poly m 0 3 := polyStepTerm_apply_image _ _ _ _ _
          _ = _ := by rw [polyQuadK4_03]
      have ht2 : polyStepTerm hn4 poly (m + 1) (polyFidx n 0) (polyFidx n m) =
          polyStepWeight poly (m + 1) *
            (-(polyTriArea poly (polyFidx n 1) (polyFidx n m) (polyFidx n (m + 1)) *
              polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n (m + 1)))) := by
        calc polyStepTerm hn4 poly (m + 1) (polyFidx n 0) (polyFidx n m)
            = polyStepTerm hn4 poly (m + 1)
                (polyQuadEmb n hn4 (m + 1) 0) (polyQuadEmb n hn4 (m + 1) 2) := by
              rw [polyQuadEmb_zero hn4 (by omega : 3 ≤ m + 1) hm1,
                polyQuadEmb_two hn4 (by omega : 3 ≤ m + 1) hm1, Nat.add_sub_cancel]
          _ = polyStepWeight poly (m + 1) * polyQuadK4 poly (m + 1) 0 2 :=
              polyStepTerm_apply_image _ _ _ _ _
          _ = _ := by rw [polyQuadK4_02, Nat.add_sub_cancel]
      rw [heq, ht1, ht2]
      have hlt := (polyStepWeight_bounds hconv hm3 hm1).1
      linarith
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi1) with hi_one | hi2
    · rw [← hi_one]
      have hj3 : 3 ≤ j.val := by omega
      rcases eq_or_lt_of_le (show j.val ≤ n - 1 by omega) with hlast | hj_le
      · rw [hlast]
        have heq : polyPsdStress hn4 poly (polyFidx n 1) (polyFidx n (n - 1)) =
            polyStepTerm hn4 poly (n - 1) (polyFidx n 1) (polyFidx n (n - 1)) := by
          dsimp [polyPsdStress]; simp only [Finset.sum_apply]
          refine Finset.sum_eq_single (n - 1) (fun k hk hkn1 ↦ ?_) (fun hnot ↦ ?_)
          · have hk_ge : 3 ≤ k := (Finset.mem_Ico.mp hk).1
            have hk_lt : k < n := (Finset.mem_Ico.mp hk).2
            refine polyStepTerm_eq_zero hn4 poly hk_ge hk_lt (Or.inr ⟨?_, ?_, ?_, ?_⟩) <;>
              rw [polyFidx_val (by omega)] <;> omega
          · exact (hnot (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).elim
        rw [heq, ← polyQuadEmb_one hn4 (by omega : 3 ≤ n - 1) (by omega : n - 1 < n),
          ← polyQuadEmb_three hn4 (by omega : 3 ≤ n - 1) (by omega : n - 1 < n),
          polyStepTerm_apply_image, polyQuadK4_13]
        have h1 := polyTriArea_nat_pos hconv (a := 0) (b := n - 1 - 1) (c := n - 1)
          (by omega) (by omega) (by omega)
        have h2 := polyTriArea_nat_pos hconv (a := 0) (b := 1) (c := n - 1 - 1)
          (by omega) (by omega) (by omega)
        nlinarith [polyStepWeight_pos hconv (n - 1), mul_pos h1 h2]
      · set m := j.val
        have hm3 : 3 ≤ m := hj3
        have hm1 : m + 1 < n := by omega
        have heq : polyPsdStress hn4 poly (polyFidx n 1) (polyFidx n m) =
            polyStepTerm hn4 poly m (polyFidx n 1) (polyFidx n m) +
              polyStepTerm hn4 poly (m + 1) (polyFidx n 1) (polyFidx n m) := by
          have hpair : ({m, m + 1} : Finset ℕ) ⊆ Finset.Ico 3 n := fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          dsimp [polyPsdStress]; simp only [Finset.sum_apply]
          rw [← Finset.sum_subset hpair fun k hk hk_not ↦ ?_]
          · rw [Finset.sum_pair (by omega)]
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
            have hk_ge : 3 ≤ k := (Finset.mem_Ico.mp hk).1
            have hk_lt : k < n := (Finset.mem_Ico.mp hk).2
            refine polyStepTerm_eq_zero hn4 poly hk_ge hk_lt (Or.inr ⟨?_, ?_, ?_, ?_⟩) <;>
              rw [polyFidx_val (by omega)] <;> omega
        have ht1 : polyStepTerm hn4 poly m (polyFidx n 1) (polyFidx n m) =
            polyStepWeight poly m *
              (-(polyTriArea poly (polyFidx n 0) (polyFidx n (m - 1)) (polyFidx n m) *
                polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n (m - 1)))) := by
          calc polyStepTerm hn4 poly m (polyFidx n 1) (polyFidx n m)
              = polyStepTerm hn4 poly m (polyQuadEmb n hn4 m 1) (polyQuadEmb n hn4 m 3) := by
                rw [polyQuadEmb_one hn4 (by omega : 3 ≤ m) (by omega : m < n),
                  polyQuadEmb_three hn4 (by omega : 3 ≤ m) (by omega : m < n)]
            _ = polyStepWeight poly m * polyQuadK4 poly m 1 3 := polyStepTerm_apply_image _ _ _ _ _
            _ = _ := by rw [polyQuadK4_13]
        have ht2 : polyStepTerm hn4 poly (m + 1) (polyFidx n 1) (polyFidx n m) =
            polyStepWeight poly (m + 1) *
              (polyTriArea poly (polyFidx n 0) (polyFidx n m) (polyFidx n (m + 1)) *
                polyTriArea poly (polyFidx n 0) (polyFidx n 1) (polyFidx n (m + 1))) := by
          calc polyStepTerm hn4 poly (m + 1) (polyFidx n 1) (polyFidx n m)
              = polyStepTerm hn4 poly (m + 1)
                  (polyQuadEmb n hn4 (m + 1) 1) (polyQuadEmb n hn4 (m + 1) 2) := by
                rw [polyQuadEmb_one hn4 (by omega : 3 ≤ m + 1) hm1,
                  polyQuadEmb_two hn4 (by omega : 3 ≤ m + 1) hm1, Nat.add_sub_cancel]
            _ = polyStepWeight poly (m + 1) * polyQuadK4 poly (m + 1) 1 2 :=
                polyStepTerm_apply_image _ _ _ _ _
            _ = _ := by rw [polyQuadK4_12, Nat.add_sub_cancel]
        rw [heq, ht1, ht2]
        have hlt := (polyStepWeight_bounds hconv hm3 hm1).2
        linarith
    · have hzero : polyPsdStress hn4 poly (polyFidx n i.val) (polyFidx n j.val) = 0 := by
        dsimp [polyPsdStress]; simp only [Finset.sum_apply]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk_ge : 3 ≤ k := (Finset.mem_Ico.mp hk).1
        have hk_lt : k < n := (Finset.mem_Ico.mp hk).2
        by_cases hik : i.val = k - 1 ∨ i.val = k
        · refine polyStepTerm_eq_zero hn4 poly hk_ge hk_lt (Or.inr ⟨?_, ?_, ?_, ?_⟩) <;>
            rw [polyFidx_val j.isLt] <;> omega
        · refine polyStepTerm_eq_zero hn4 poly hk_ge hk_lt (Or.inl ⟨?_, ?_, ?_, ?_⟩) <;>
            rw [polyFidx_val i.isLt] <;> omega
      linarith

/-- **Explicit PSD stress construction (Step 2)**: every strictly positively convex $n$-gon
($4 \le n$) in $\mathbb{R}^2$ admits an equilibrium stress $\omega_0$ on $K_n$ that is strictly
positive on boundary edges, non-positive on non-boundary vertex pairs, and has positive
semidefinite stress matrix $\Omega(\omega_0) \succeq 0$. -/
theorem exists_posSemidef_stressMatrix_of_isStrictlyPosConvex {n : ℕ} (hn4 : 4 ≤ n)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) :
    ∃ ω₀ : Fin n → Fin n → ℝ,
      IsEquilibriumStress (⊤ : SimpleGraph (Fin n)) (fun i ↦ poly i) ω₀ ∧
      (∀ i : Fin n, 0 < ω₀ i (finRotate n i)) ∧
      (∀ i j : Fin n, j ≠ i → j ≠ finRotate n i → finRotate n j ≠ i → ω₀ i j ≤ 0) ∧
      (stressMatrix ω₀).PosSemidef := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨polyPsdStress hn4 poly, polyPsdStress_isEquilibrium hn4 poly,
    polyPsdStress_bdy_pos hn4 hconv, fun i j hij hj_rot hi_rot ↦ ?_,
    polyPsdStress_posSemidef hn4 hconv⟩
  rcases lt_or_gt_of_ne hij.symm with hlt | hgt
  · exact polyPsdStress_nonbdy_nonpos_of_lt hn4 hconv hlt hj_rot hi_rot
  · rw [(polyPsdStress_isEquilibrium hn4 poly).1.symm]
    exact polyPsdStress_nonbdy_nonpos_of_lt hn4 hconv hgt hi_rot.symm hj_rot.symm

end Step2Existence

/-! ### Section 4: Homotopy to Positive Semidefiniteness and Cyclic Theorem (Step 3) -/

section HomotopyStep3

/-- **Connelly's theorem for strictly positively convex polygons (complete-graph kernel form)**:
for a strictly positively convex $n$-gon ($4 \le n$) in $\mathbb{R}^2$ and any complete-graph
equilibrium stress $\omega$ strictly positive on consecutive boundary edges and non-positive on
non-boundary vertex pairs, $\Omega(\omega) \succeq 0$ and
$\mathrm{rank}(\Omega(\omega)) = n - 3$. -/
theorem posSemidef_and_rank_stressMatrix_of_isStrictlyPosConvex {n : ℕ} (hn4 : 4 ≤ n)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) {ω : Fin n → Fin n → ℝ}
    (hω : IsEquilibriumStress (⊤ : SimpleGraph (Fin n)) (fun i ↦ poly i) ω)
    (hbdy : ∀ i : Fin n, 0 < ω i (finRotate n i))
    (hint : ∀ i j : Fin n, j ≠ i → j ≠ finRotate n i → finRotate n j ≠ i → ω i j ≤ 0) :
    (stressMatrix ω).PosSemidef ∧ (stressMatrix ω).rank = n - 3 := by
  have hrank := rank_stressMatrix_eq_of_isStrictlyPosConvex hn4 hconv hω hbdy hint
  refine ⟨?_, hrank⟩
  obtain ⟨ω₀, hω₀_eq, hbdy₀, hint₀, hω₀_psd⟩ :=
    exists_posSemidef_stressMatrix_of_isStrictlyPosConvex hn4 hconv
  have hω_sym : ∀ i j : Fin n, ω i j = ω j i := hω.1.symm
  have hω₀_sym : ∀ i j : Fin n, ω₀ i j = ω₀ j i := hω₀_eq.1.symm
  have hω_herm : (stressMatrix ω).IsHermitian := isHermitian_stressMatrix_of_symm hω_sym
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hω_herm, fun x ↦ ?_⟩
  by_contra hx_lt
  push Not at hx_lt
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.comap (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap
      (LinearMap.range (stressAffineEvalMap (fun i ↦ poly i)))
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Kᗮ
  have hK_fin : Module.finrank ℝ K = 3 := by
    let e := (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv
    have hmap : K = Submodule.map e.symm.toLinearMap
        (LinearMap.range (stressAffineEvalMap (fun i ↦ poly i))) := by
      ext u; simp [K, Submodule.mem_comap, e]
    rw [hmap, LinearEquiv.finrank_map_eq]
    exact finrank_range_stressAffineEvalMap_of_affineSpan_eq_top
      (affineSpan_range_eq_top_of_isStrictlyPosConvex hconv)
  have hW_fin : Module.finrank ℝ W = n - 3 := by
    have hsum : Module.finrank ℝ K + Module.finrank ℝ W =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := K.finrank_add_finrank_orthogonal
    have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    rw [hK_fin, hE] at hsum
    omega
  have hW_ne : W ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hW_fin
    omega
  obtain ⟨w0, hw0_mem, hw0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
  let S_W : Set (EuclideanSpace ℝ (Fin n)) :=
    (W : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1
  have hS_W_ne : S_W.Nonempty := by
    refine ⟨‖w0‖⁻¹ • w0, W.smul_mem _ hw0_mem, ?_⟩
    simp [norm_smul, norm_ne_zero_iff.mpr hw0_ne]
  have hS_W_comp : IsCompact S_W :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).inter_left W.isClosed_of_finiteDimensional
  -- Decompose x into K + W
  let xE : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm x
  obtain ⟨k, hk, w, hw, hxw⟩ := K.exists_add_mem_mem_orthogonal xE
  have hx_eq : x = k.ofLp + w.ofLp := by
    simpa [xE] using congrArg WithLp.ofLp hxw
  have hk_ker : k.ofLp ∈ LinearMap.ker (stressMatrix ω).mulVecLin :=
    range_stressAffineEvalMap_le_ker_stressMatrix hω hk
  have hk_mul : stressMatrix ω *ᵥ k.ofLp = 0 := LinearMap.mem_ker.mp hk_ker
  have hw_lt : w.ofLp ⬝ᵥ (stressMatrix ω *ᵥ w.ofLp) < 0 := by
    have hsym_mul : k.ofLp ⬝ᵥ (stressMatrix ω *ᵥ w.ofLp) =
        w.ofLp ⬝ᵥ (stressMatrix ω *ᵥ k.ofLp) :=
      (isSymm_stressMatrix_of_symm hω_sym).dotProduct_mulVec_comm (x := k.ofLp) (y := w.ofLp)
    calc w.ofLp ⬝ᵥ (stressMatrix ω *ᵥ w.ofLp)
        = (k.ofLp + w.ofLp) ⬝ᵥ (stressMatrix ω *ᵥ (k.ofLp + w.ofLp)) := by
          simp [Matrix.mulVec_add, hk_mul, hsym_mul]
      _ = x ⬝ᵥ (stressMatrix ω *ᵥ x) := by rw [← hx_eq]
      _ < 0 := by simpa using hx_lt
  have hw_ne0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_lt
  let u1 : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
  have hu1_mem : u1 ∈ S_W := ⟨W.smul_mem _ hw, by simp [u1, norm_smul, norm_ne_zero_iff.mpr hw_ne0]⟩
  have hu1_lt : u1.ofLp ⬝ᵥ (stressMatrix ω *ᵥ u1.ofLp) < 0 := by
    have hnorm_pos : 0 < ‖w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hw_ne0)
    have heq : u1.ofLp ⬝ᵥ (stressMatrix ω *ᵥ u1.ofLp) =
        (‖w‖⁻¹ ^ 2) * (w.ofLp ⬝ᵥ (stressMatrix ω *ᵥ w.ofLp)) := by
      simp only [u1, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul]
      ring
    rw [heq]
    exact mul_neg_of_pos_of_neg (pow_pos hnorm_pos 2) hw_lt
  -- Family of stress matrices along the segment (1 - t) • ω₀ + t • ω
  let ωt (t : ℝ) : Fin n → Fin n → ℝ := (1 - t) • ω₀ + t • ω
  let g (t : ℝ) (u : EuclideanSpace ℝ (Fin n)) : ℝ := u.ofLp ⬝ᵥ (stressMatrix (ωt t) *ᵥ u.ofLp)
  have hg_cont : ∀ t : ℝ, Continuous (g t) := fun t ↦ by
    have heval : ∀ i : Fin n, Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦ u i) := fun i ↦
      (continuous_apply i).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous
    simp only [g, dotProduct, Matrix.mulVec, Finset.mul_sum]
    fun_prop
  have hg_aff : ∀ t : ℝ, ∀ u : EuclideanSpace ℝ (Fin n),
      g t u = (1 - t) * g 0 u + t * g 1 u := fun t u ↦ by
    have hωt : stressMatrix (ωt t) = (1 - t) • stressMatrix ω₀ + t • stressMatrix ω := by
      simp [ωt, stressMatrix_add, stressMatrix_smul]
    have h0 : ωt 0 = ω₀ := by simp [ωt]
    have h1 : ωt 1 = ω := by simp [ωt]
    dsimp [g]
    rw [hωt, h0, h1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  let m (t : ℝ) : ℝ := sInf ((g t) '' S_W)
  have hm_att : ∀ t : ℝ, ∃ u ∈ S_W, m t = g t u ∧ ∀ v ∈ S_W, m t ≤ g t v := fun t ↦ by
    obtain ⟨u, hu_mem, hu_min⟩ := hS_W_comp.exists_isMinOn hS_W_ne (hg_cont t).continuousOn
    have hmin_eq : m t = g t u := by
      refine le_antisymm ?_ ?_
      · exact csInf_le ⟨g t u, by rintro _ ⟨v, hv, rfl⟩; exact hu_min hv⟩ ⟨u, hu_mem, rfl⟩
      · exact le_csInf (hS_W_ne.image (g t)) (by rintro _ ⟨v, hv, rfl⟩; exact hu_min hv)
    exact ⟨u, hu_mem, hmin_eq, fun v hv ↦ hmin_eq ▸ hu_min hv⟩
  let C : ℝ := ∑ i : Fin n, ∑ j : Fin n, |stressMatrix ω i j - stressMatrix ω₀ i j|
  have hg_lip : ∀ t s : ℝ, ∀ u ∈ S_W, |g t u - g s u| ≤ C * |t - s| := fun t s u hu ↦ by
    have hnorm1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu.2
    have hcoord : ∀ i : Fin n, |u i| ≤ 1 := fun i ↦ by
      calc |u i| = ‖u i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖u‖ := PiLp.norm_apply_le u i
        _ = 1 := hnorm1
    have hdiff : g t u - g s u = (t - s) * (g 1 u - g 0 u) := by
      rw [hg_aff t u, hg_aff s u]; ring
    have hquad : g 1 u - g 0 u =
        ∑ i : Fin n, ∑ j : Fin n, (stressMatrix ω i j - stressMatrix ω₀ i j) * (u i * u j) := by
      simp only [g, show ωt 1 = ω by simp [ωt], show ωt 0 = ω₀ by simp [ωt], dotProduct,
        Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hbound : |g 1 u - g 0 u| ≤ C := by
      rw [hquad]
      calc |∑ i : Fin n, ∑ j : Fin n, (stressMatrix ω i j - stressMatrix ω₀ i j) * (u i * u j)|
          ≤ ∑ i : Fin n, |∑ j : Fin n,
              (stressMatrix ω i j - stressMatrix ω₀ i j) * (u i * u j)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n,
              |(stressMatrix ω i j - stressMatrix ω₀ i j) * (u i * u j)| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ C := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul]
            have hij : |u i| * |u j| ≤ 1 := by
              nlinarith [abs_nonneg (u i), abs_nonneg (u j), hcoord i, hcoord j]
            exact mul_le_of_le_one_right (abs_nonneg _) hij
    rw [hdiff, abs_mul, mul_comm |t - s|]
    exact mul_le_mul_of_nonneg_right hbound (abs_nonneg (t - s))
  have hm_cont : Continuous m := by
    rw [Metric.continuous_iff]
    intro t ε hε
    refine ⟨ε / (C + 1), div_pos hε (by positivity), fun s hs ↦ ?_⟩
    obtain ⟨ut, hut_mem, hut_eq, hut_min⟩ := hm_att t
    obtain ⟨us, hus_mem, hus_eq, hus_min⟩ := hm_att s
    have h1 : m t - m s ≤ g t us - g s us := by linarith [hut_min us hus_mem]
    have h2 : m s - m t ≤ g s ut - g t ut := by linarith [hus_min ut hut_mem]
    have habs : |m s - m t| ≤ C * |s - t| := by
      rw [abs_le]
      constructor
      · have := hg_lip t s us hus_mem
        rw [abs_sub_comm t s] at this
        linarith [(abs_le.mp this).2]
      · have := hg_lip s t ut hut_mem
        linarith [(abs_le.mp this).2]
    have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hs_lt : |s - t| < ε / (C + 1) := by simpa [Real.dist_eq] using hs
    have hmul : C * |s - t| < ε := by
      by_cases hC0 : C = 0
      · rw [hC0, zero_mul]; exact hε
      · calc C * |s - t| < C * (ε / (C + 1)) := mul_lt_mul_of_pos_left hs_lt (hC.lt_of_ne' hC0)
          _ ≤ (C + 1) * (ε / (C + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith) (div_pos hε (by positivity)).le
          _ = ε := mul_div_cancel₀ _ (by linarith)
    rw [Real.dist_eq]
    linarith
  have hm0_pos : 0 < m 0 := by
    obtain ⟨u0, hu0_mem, hu0_eq, _⟩ := hm_att 0
    rw [hu0_eq]
    have hge0 : 0 ≤ g 0 u0 := by
      dsimp [g]; rw [show ωt 0 = ω₀ by simp [ωt]]
      simpa using hω₀_psd.dotProduct_mulVec_nonneg u0.ofLp
    refine hge0.lt_of_ne' fun h0 ↦ ?_
    have hker0 : u0.ofLp ∈ LinearMap.ker (stressMatrix ω₀).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact hω₀_psd.dotProduct_mulVec_zero_iff.mp (by
        simpa [g, show ωt 0 = ω₀ by simp [ωt]] using h0)
    rw [ker_stressMatrix_eq_range_stressAffineEvalMap_of_isStrictlyPosConvex hn4 hconv hω₀_eq
      hbdy₀ hint₀] at hker0
    have hu0_K : u0 ∈ K := hker0
    have hu0_orth : ⟪u0, u0⟫_ℝ = 0 := hu0_mem.1 u0 hu0_K
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hu0_mem.2] at hu0_orth
    norm_num at hu0_orth
  have hm1_neg : m 1 < 0 := by
    obtain ⟨u1', _, _, hu1'_min⟩ := hm_att 1
    have hle := hu1'_min u1 hu1_mem
    have hg1 : g 1 u1 < 0 := by
      simpa [g, show ωt 1 = ω by simp [ωt]] using hu1_lt
    linarith
  have hmem_Icc : (0 : ℝ) ∈ Set.Icc (m 1) (m 0) := ⟨hm1_neg.le, hm0_pos.le⟩
  obtain ⟨tstar, htstar_Icc, htstar_zero⟩ :=
    intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hm_cont.continuousOn hmem_Icc
  obtain ⟨ustar, hustar_mem, hustar_eq, hustar_min⟩ := hm_att tstar
  have hg_star_nn : ∀ v ∈ W, 0 ≤ g tstar v := fun v hv ↦ by
    by_cases hv0 : v = 0
    · subst hv0; simp [g]
    · have hv_mem : ‖v‖⁻¹ • v ∈ S_W :=
        ⟨W.smul_mem _ hv, by simp [norm_smul, norm_ne_zero_iff.mpr hv0]⟩
      have hle : 0 ≤ g tstar (‖v‖⁻¹ • v) := by
        linarith [htstar_zero, hustar_min _ hv_mem]
      have hscale : g tstar (‖v‖⁻¹ • v) = (‖v‖⁻¹ ^ 2) * g tstar v := by
        simp only [g, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul]
        ring
      rw [hscale] at hle
      exact nonneg_of_mul_nonneg_right hle (pow_pos (inv_pos.mpr (norm_pos_iff.mpr hv0)) 2)
  have hωstar_eq : IsEquilibriumStress (⊤ : SimpleGraph (Fin n)) (fun i ↦ poly i) (ωt tstar) := by
    refine ⟨⟨fun i j ↦ ?_, fun i j hnot ↦ ?_⟩, fun i ↦ ?_⟩
    · simp [ωt, hω₀_eq.1.symm i j, hω.1.symm i j]
    · simp [ωt, hω₀_eq.1.eq_zero_of_not_adj hnot, hω.1.eq_zero_of_not_adj hnot]
    · simp only [ωt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
        Finset.sum_add_distrib, ← Finset.smul_sum, hω₀_eq.2 i, hω.2 i, smul_zero, add_zero]
  have hωstar_psd : (stressMatrix (ωt tstar)).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_stressMatrix_of_symm hωstar_eq.1.symm, fun y ↦ ?_⟩
    let yE : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm y
    obtain ⟨ky, hky, wy, hwy, hyw⟩ := K.exists_add_mem_mem_orthogonal yE
    have hy_eq : y = ky.ofLp + wy.ofLp := by
      simpa [yE] using congrArg WithLp.ofLp hyw
    have hky_ker : ky.ofLp ∈ LinearMap.ker (stressMatrix (ωt tstar)).mulVecLin :=
      range_stressAffineEvalMap_le_ker_stressMatrix hωstar_eq hky
    have hky_mul : stressMatrix (ωt tstar) *ᵥ ky.ofLp = 0 := LinearMap.mem_ker.mp hky_ker
    have hsym_mul : ky.ofLp ⬝ᵥ (stressMatrix (ωt tstar) *ᵥ wy.ofLp) =
        wy.ofLp ⬝ᵥ (stressMatrix (ωt tstar) *ᵥ ky.ofLp) :=
      (isSymm_stressMatrix_of_symm hωstar_eq.1.symm).dotProduct_mulVec_comm
        (x := ky.ofLp) (y := wy.ofLp)
    have hquad_eq : y ⬝ᵥ (stressMatrix (ωt tstar) *ᵥ y) = g tstar wy := by
      rw [hy_eq]
      simp [g, Matrix.mulVec_add, hky_mul, hsym_mul]
    rw [star_trivial, hquad_eq]
    exact hg_star_nn wy hwy
  have hustar_ker : ustar.ofLp ∈ LinearMap.ker (stressMatrix (ωt tstar)).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hωstar_psd.dotProduct_mulVec_zero_iff.mp (by
      simpa [g] using (hustar_eq.symm.trans htstar_zero))
  have hbdy_star : ∀ i : Fin n, 0 < ωt tstar i (finRotate n i) := fun i ↦ by
    obtain ⟨ht0, ht1⟩ := htstar_Icc
    dsimp [ωt]
    rcases eq_or_lt_of_le ht0 with rfl | ht0_pos
    · simpa using hbdy₀ i
    · rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
      · simpa using hbdy i
      · have h1 : 0 < (1 - tstar) * ω₀ i (finRotate n i) := mul_pos (by linarith) (hbdy₀ i)
        have h2 : 0 < tstar * ω i (finRotate n i) := mul_pos ht0_pos (hbdy i)
        linarith
  have hint_star : ∀ i j : Fin n, j ≠ i → j ≠ finRotate n i → finRotate n j ≠ i →
      ωt tstar i j ≤ 0 := fun i j hij hj_rot hi_rot ↦ by
    obtain ⟨ht0, ht1⟩ := htstar_Icc
    dsimp [ωt]
    have h1 : (1 - tstar) * ω₀ i j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (hint₀ i j hij hj_rot hi_rot)
    have h2 : tstar * ω i j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0
      (hint i j hij hj_rot hi_rot)
    linarith
  rw [ker_stressMatrix_eq_range_stressAffineEvalMap_of_isStrictlyPosConvex hn4 hconv hωstar_eq
    hbdy_star hint_star] at hustar_ker
  have hustar_K : ustar ∈ K := hustar_ker
  have hustar_orth : ⟪ustar, ustar⟫_ℝ = 0 := hustar_mem.1 ustar hustar_K
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp hustar_mem.2] at hustar_orth
  norm_num at hustar_orth

/-- **Connelly's theorem for strictly positively convex polygons (graph version, non-positive
interior)**: for any spanning graph $G$ on $\mathrm{Fin}\,n$ ($4 \le n$) and any $G$-equilibrium
stress $\omega$ of a strictly positively convex polygon that is strictly positive on consecutive
boundary edges (which automatically forces those edges to lie in $G$) and non-positive on
$G$-interior edges, $\Omega(\omega) \succeq 0$ and $\mathrm{rank}(\Omega(\omega)) = n - 3$. -/
theorem posSemidef_and_rank_stressMatrix_of_isStrictlyPosConvex_graph_nonpos {n : ℕ} (hn4 : 4 ≤ n)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    {G : SimpleGraph (Fin n)} {ω : Fin n → Fin n → ℝ}
    (hω : IsEquilibriumStress G (fun i ↦ poly i) ω)
    (hbdy : ∀ i : Fin n, 0 < ω i (finRotate n i))
    (hint : ∀ i j : Fin n, G.Adj i j → j ≠ finRotate n i → finRotate n j ≠ i → ω i j ≤ 0) :
    (stressMatrix ω).PosSemidef ∧ (stressMatrix ω).rank = n - 3 := by
  have hω_top : IsEquilibriumStress (⊤ : SimpleGraph (Fin n)) (fun i ↦ poly i) ω :=
    ⟨hω.1.mono le_top, hω.2⟩
  have hint_top : ∀ i j : Fin n, j ≠ i → j ≠ finRotate n i → finRotate n j ≠ i → ω i j ≤ 0 := by
    intro i j hij hj_rot hi_rot
    by_cases hadj : G.Adj i j
    · exact hint i j hadj hj_rot hi_rot
    · rw [hω.1.eq_zero_of_not_adj hadj]
  exact posSemidef_and_rank_stressMatrix_of_isStrictlyPosConvex hn4 hconv hω_top hbdy hint_top

/-- **Connelly's theorem for strictly positively convex polygons (graph version, strict negative
interior)**: specialization of
`EuclideanGeometry.posSemidef_and_rank_stressMatrix_of_isStrictlyPosConvex_graph_nonpos` when all
$G$-interior edges carry strictly negative stress. -/
theorem posSemidef_and_rank_stressMatrix_of_isStrictlyPosConvex_graph {n : ℕ} (hn4 : 4 ≤ n)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    {G : SimpleGraph (Fin n)} {ω : Fin n → Fin n → ℝ}
    (hω : IsEquilibriumStress G (fun i ↦ poly i) ω)
    (hbdy : ∀ i : Fin n, 0 < ω i (finRotate n i))
    (hint : ∀ i j : Fin n, G.Adj i j → j ≠ finRotate n i → finRotate n j ≠ i → ω i j < 0) :
    (stressMatrix ω).PosSemidef ∧ (stressMatrix ω).rank = n - 3 :=
  posSemidef_and_rank_stressMatrix_of_isStrictlyPosConvex_graph_nonpos hn4 hconv hω hbdy
    (fun i j hadj hj_rot hi_rot ↦ (hint i j hadj hj_rot hi_rot).le)

/-- **Vacuous $n = 3$ boundary case**: a strictly positively convex triangle admits no equilibrium
stress that is strictly positive on all three boundary edges. -/
theorem not_exists_pos_boundary_equilibriumStress_three
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 3}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) :
    ¬∃ ω : Fin 3 → Fin 3 → ℝ,
      IsEquilibriumStress (⊤ : SimpleGraph (Fin 3)) (fun i ↦ poly i) ω ∧
      ∀ i : Fin 3, 0 < ω i (finRotate 3 i) := by
  rintro ⟨ω, hω, hbdy⟩
  have h01 : finRotate 3 0 = 1 := by decide
  have h12 : finRotate 3 1 = 2 := by decide
  have h20 : finRotate 3 2 = 0 := by decide
  have hpos01 : 0 < ω 0 1 := h01 ▸ hbdy 0
  have hpos20 : 0 < ω 2 0 := h20 ▸ hbdy 2
  have heq0 : ω 0 1 • (poly 0 - poly 1) + ω 0 2 • (poly 0 - poly 2) = 0 := by
    have h := hω.2 0
    rw [Fin.sum_univ_three] at h
    simpa [sub_self, smul_zero, zero_add] using h
  have heval := congrArg (stdPlaneOrientation.areaForm (poly 1 - poly 0)) heq0
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    show poly 0 - poly 1 = -(poly 1 - poly 0) by abel, map_neg,
    stdPlaneOrientation.areaForm_apply_self, neg_zero, mul_zero, zero_add, map_zero,
    show poly 0 - poly 2 = -(poly 2 - poly 0) by abel, map_neg, mul_neg] at heval
  have harea : 0 < stdPlaneOrientation.areaForm (poly 1 - poly 0) (poly 2 - poly 0) :=
    areaForm_sub_pos_of_lt hconv (by decide) (by decide)
  have hω02 : ω 0 2 = 0 := by
    rcases mul_eq_zero.mp (neg_eq_zero.mp heval) with h0 | h0
    · exact h0
    · exact absurd h0 harea.ne'
  rw [hω.1.symm 0 2] at hω02
  linarith

end HomotopyStep3

end EuclideanGeometry

