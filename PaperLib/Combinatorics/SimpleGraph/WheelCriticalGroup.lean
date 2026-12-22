module

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Torsion

import TauCeti.LinearAlgebra.FreeModule.Int
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.Int

/-!
# Wheel Graphs and Their Critical Groups (Biggs's Theorem)

Reuses `SimpleGraph.wheelGraph n` on `Option (Fin n)` (hub `none`, rim `cycleGraph n`) from
`PaperLib.Combinatorics.FailedZeroForcing.Products`, proves the general Laplacian cokernel
splitting on `Option V`, and establishes Biggs's theorem (1999) for
all `n ≥ 3`:
* Odd `n ≥ 3`: `wheelCriticalGroup n ≃+ ZMod (Nat.lucas n) × ZMod (Nat.lucas n)`.
* Even `n ≥ 4`: `wheelCriticalGroup n ≃+ ZMod (Nat.fib n) × ZMod (5 * Nat.fib n)`.
* All `n ≥ 3`: `Nat.card (wheelCriticalGroup n) = Nat.lucas (2 * n) - 2`,
  `(wheelReducedLaplacian n).det = (Nat.lucas (2 * n): ℤ) - 2`, and
  `¬ IsAddCyclic (wheelCriticalGroup n)`.

Lucas numbers `Nat.lucas` are reused from `PaperLib.Data.Nat.Zeckendorf`.

## Main declarations & source correspondence

* `reducedLaplacian_posDef`, `reducedLaplacian_det_pos`,
  `natCard_reducedCokernel_eq_det`, `laplacianCokernelEquivReducedProdInt`,
  `reducedCokernelEquivTorsion`.
*: `wheelGraph_connected`,
  `wheelGraph_neighborFinset_none`, `wheelGraph_neighborFinset_some`, `wheelGraph_degree_none`,
  `wheelGraph_degree_some` (over `SimpleGraph.wheelGraph` from
  `PaperLib.Combinatorics.FailedZeroForcing.Products`).
* `wheelReducedLaplacian`, `wheelReducedLaplacian_def`,
  `wheelReducedLaplacian_isSymm`, `wheelReducedLaplacian_apply_diag`,
  `wheelReducedLaplacian_apply_of_adj`, `wheelReducedLaplacian_apply_of_ne_of_not_adj`,
  `wheelCriticalGroup`, `wheelFullCokernelEquiv`, `wheelCriticalGroupEquivTorsion`,
  `wheelReducedLaplacian_det_pos`, `natCard_wheelCriticalGroup_eq_det`.
* `wheelTwoByTwo`, `wheelTwoByTwo_def`,
  `wheelCriticalGroupEquivTwoByTwo`.
* `fib_add_two_mul_lucas`, `fib_mul_lucas_add_two`,
  `lucas_sq_sub_lucas_add_two_mul_lucas_sub_two`, `wheelTwoByTwo_det`.
* `wheelCriticalGroupEquivOdd`,
  `wheelCriticalGroupEquivEven`.
* `natCard_wheelCriticalGroup`,
  `wheelReducedLaplacian_det`, `isAddCyclic_zmod_prod_iff`,
  `not_isAddCyclic_zmod_prod_of_two_le_gcd`, `not_isAddCyclic_zmod_prod_mul`,
  `not_isAddCyclic_wheelCriticalGroup`.
* `wheelCriticalGroupThreeEquiv`,
  `natCard_wheelCriticalGroup_three`, `wheelReducedLaplacian_det_three`,
  `not_isAddCyclic_wheelCriticalGroup_three`, `wheelCriticalGroupFourEquiv`,
  `natCard_wheelCriticalGroup_four`, `wheelReducedLaplacian_det_four`,
  `not_isAddCyclic_wheelCriticalGroup_four`, `wheelCriticalGroupSixEquiv`,
  `natCard_wheelCriticalGroup_six`, `wheelReducedLaplacian_det_six`,
  `not_isAddCyclic_wheelCriticalGroup_six`, `natCard_wheelCriticalGroup_two`,
  `isAddCyclic_wheelCriticalGroup_two`.

## References

* Krisztián Dsupin, Szabolcs Tengely, *Discrete logarithm problem in some families of sandpile
  groups*, arXiv:2011.08296 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Matrix

/-! ### General Laplacian cokernel splitting on `Option V` -/

section GeneralLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem sum_lapMatrix_mulVec_eq_zero {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (x : W → ℤ) :
    ∑ u : W, (G.lapMatrix ℤ *ᵥ x) u = 0 := by
  have h1 : (1 : W → ℤ) ⬝ᵥ (G.lapMatrix ℤ *ᵥ x) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, G.isSymm_lapMatrix ℤ,
      G.lapMatrix_mulVec_one_eq_zero ℤ, zero_dotProduct]
  simpa [dotProduct] using h1

/-- For a connected finite graph `G` on `Option V`, the reduced Laplacian obtained by deleting
vertex `none` is positive definite over `ℝ`. -/
theorem reducedLaplacian_posDef (G : SimpleGraph (Option V)) [DecidableRel G.Adj]
    (hG : G.Connected) :
    (((G.lapMatrix ℤ).submatrix some some).map (Int.cast : ℤ → ℝ)).PosDef := by
  rw [show ((G.lapMatrix ℤ).submatrix some some).map (Int.cast : ℤ → ℝ) =
      (G.lapMatrix ℝ).submatrix some some from by
    ext i j; simp only [Matrix.map_apply, Matrix.submatrix_apply, lapMatrix, Matrix.sub_apply,
      degMatrix, Matrix.diagonal_apply, adjMatrix_apply]; split_ifs <;> simp]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; exact congrFun (congrFun (G.isSymm_lapMatrix ℝ) (some i)) (some j)
  · rw [star_trivial, show x ⬝ᵥ ((G.lapMatrix ℝ).submatrix some some *ᵥ x) =
        (Option.elim' 0 x) ⬝ᵥ (G.lapMatrix ℝ *ᵥ Option.elim' 0 x) from by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_option, Option.elim'_none,
        Option.elim'_some, zero_mul, mul_zero, zero_add, Matrix.submatrix_apply]]
    have hnn : 0 ≤ (Option.elim' 0 x) ⬝ᵥ (G.lapMatrix ℝ *ᵥ Option.elim' 0 x) := by
      simpa [star_trivial] using
        (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg (Option.elim' 0 x)
    refine lt_of_le_of_ne hnn fun heq ↦ hx <| funext fun i ↦ ?_
    have hr := (G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable ℝ
      (Option.elim' 0 x)).mp (by simpa [Matrix.toLinearMap₂'_apply'] using heq.symm)
    simpa using hr (some i) none (hG.preconnected (some i) none)

/-- For a connected finite graph `G` on `Option V`, the integer reduced Laplacian has strictly
positive determinant. -/
theorem reducedLaplacian_det_pos (G : SimpleGraph (Option V)) [DecidableRel G.Adj]
    (hG : G.Connected) : 0 < ((G.lapMatrix ℤ).submatrix some some).det := by
  have hpos := (reducedLaplacian_posDef G hG).det_pos
  rw [show (((G.lapMatrix ℤ).submatrix some some).map (Int.cast : ℤ → ℝ)).det =
      (((G.lapMatrix ℤ).submatrix some some).det : ℝ) from by
    simpa using (RingHom.map_det (Int.castRingHom ℝ) ((G.lapMatrix ℤ).submatrix some some)).symm]
    at hpos
  exact_mod_cast hpos

/-- For a connected finite graph `G` on `Option V`, the cardinality of the reduced Laplacian
cokernel equals the determinant of the reduced Laplacian. -/
theorem natCard_reducedCokernel_eq_det (G : SimpleGraph (Option V)) [DecidableRel G.Adj]
    (hG : G.Connected) :
    Nat.card ((V → ℤ) ⧸ LinearMap.range ((G.lapMatrix ℤ).submatrix some some).mulVecLin) =
      ((G.lapMatrix ℤ).submatrix some some).det.natAbs := by
  set Lr := (G.lapMatrix ℤ).submatrix some some
  have hpos : 0 < Lr.det := reducedLaplacian_det_pos G hG
  let b := Pi.basisFun ℤ V
  have hidx := LinearMap.index_range_eq_natAbs_det_toMatrix b b Lr.mulVecLin
  rw [show LinearMap.toMatrix b b Lr.mulVecLin = Lr from by
    ext i j; simp [b, Matrix.mulVec_single], AddSubgroup.index_eq_card] at hidx
  exact Int.ofNat_inj.mp (by
    rw [Int.natAbs_of_nonneg hpos.le, ← Int.natAbs_of_nonneg hpos.le]
    exact congrArg Int.ofNat hidx)

/-- For any finite graph `G` on `Option V`, the full integer Laplacian cokernel splits as the
direct product of the reduced Laplacian cokernel (deleting vertex `none`) and `ℤ`. -/
noncomputable def laplacianCokernelEquivReducedProdInt
    (G : SimpleGraph (Option V)) [DecidableRel G.Adj] :
    ((Option V → ℤ) ⧸ LinearMap.range (G.lapMatrix ℤ).mulVecLin) ≃+
      ((V → ℤ) ⧸ LinearMap.range ((G.lapMatrix ℤ).submatrix some some).mulVecLin) × ℤ := by
  set L := G.lapMatrix ℤ; set Lr := L.submatrix some some
  let f : (Option V → ℤ) →ₗ[ℤ] (((V → ℤ) ⧸ LinearMap.range Lr.mulVecLin) × ℤ) :=
    { toFun := fun y ↦ (Submodule.Quotient.mk (y ∘ some), ∑ u, y u)
      map_add' := fun x y ↦ Prod.ext rfl (by simp [Finset.sum_add_distrib])
      map_smul' := fun r y ↦ Prod.ext rfl (by
        change ∑ u, r * y u = r * ∑ u, y u; rw [← Finset.mul_sum]) }
  have hsurj : Function.Surjective f := fun ⟨q, s⟩ ↦ Quotient.inductionOn q fun v ↦
    ⟨Option.elim' (s - ∑ i, v i) v, Prod.ext rfl (by simp [f, Fintype.sum_option])⟩
  have hker : LinearMap.range L.mulVecLin = LinearMap.ker f := by
    ext y; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, LinearMap.mem_ker, Prod.ext_iff,
      Prod.fst_zero, Prod.snd_zero, f, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.Quotient.mk_eq_zero]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      refine ⟨⟨fun i ↦ x (some i) - x none, ?_⟩, sum_lapMatrix_mulVec_eq_zero G x⟩
      have hd : L *ᵥ (x - x none • (1 : Option V → ℤ)) = L *ᵥ x := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, G.lapMatrix_mulVec_one_eq_zero ℤ,
          smul_zero, sub_zero]
      ext i; rw [Function.comp_apply, ← hd]
      simp [Matrix.mulVec, dotProduct, Fintype.sum_option, Lr]
    · rintro ⟨⟨u, hu⟩, hsum⟩; refine ⟨Option.elim' 0 u, ?_⟩
      have hs : ∀ i : V, (L *ᵥ Option.elim' 0 u) (some i) = y (some i) := fun i ↦ by
        simpa [Matrix.mulVec, dotProduct, Fintype.sum_option, Lr] using congrFun hu i
      ext v; cases v with
      | some i => exact hs i
      | none =>
        have hs1 := sum_lapMatrix_mulVec_eq_zero G (Option.elim' 0 u)
        rw [Fintype.sum_option] at hs1 hsum
        linarith [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hs i]
  exact ((Submodule.quotEquivOfEq _ _ hker).trans (f.quotKerEquivOfSurjective hsurj)).toAddEquiv

/-- For a connected finite graph `G` on `Option V`, the reduced Laplacian cokernel is isomorphic
to the torsion subgroup of the full Laplacian cokernel. -/
noncomputable def reducedCokernelEquivTorsion (G : SimpleGraph (Option V)) [DecidableRel G.Adj]
    (hG : G.Connected) :
    ((V → ℤ) ⧸ LinearMap.range ((G.lapMatrix ℤ).submatrix some some).mulVecLin) ≃+
      AddCommGroup.torsion ((Option V → ℤ) ⧸ LinearMap.range (G.lapMatrix ℤ).mulVecLin) := by
  set Qr := (V → ℤ) ⧸ LinearMap.range ((G.lapMatrix ℤ).submatrix some some).mulVecLin
  set Qf := (Option V → ℤ) ⧸ LinearMap.range (G.lapMatrix ℤ).mulVecLin
  have hcp : 0 < Nat.card Qr := by
    rw [natCard_reducedCokernel_eq_det G hG]; have := reducedLaplacian_det_pos G hG; omega
  let e : Qf ≃+ Qr × ℤ := laplacianCokernelEquivReducedProdInt G
  have hmem : ∀ x : Qf, x ∈ AddCommGroup.torsion Qf ↔ (e x).2 = 0 := fun x ↦ by
    change IsOfFinAddOrder x ↔ (e x).2 = 0; rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨fun ⟨n, hn, hnx⟩ ↦ ?_, fun hx2 ↦ ⟨Nat.card Qr, hcp, e.injective ?_⟩⟩
    · have h0 : n • (e x).2 = 0 := by
        have := congrArg Prod.snd (map_nsmul e n x); rw [hnx, map_zero] at this
        simpa using this.symm
      simp only [nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero] at h0; exact h0.resolve_left hn.ne'
    · rw [map_nsmul, map_zero]
      exact Prod.ext (addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard (e x).1))
        (by simp [hx2])
  exact
    { toFun := fun q ↦ ⟨e.symm (q, 0), (hmem _).mpr (by simp)⟩
      invFun := fun x ↦ (e x.val).1, left_inv := fun q ↦ by simp
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        change e.symm ((e x).1, 0) = x; rw [← (hmem x).mp hx, Prod.mk.eta, e.symm_apply_apply]
      map_add' := fun a b ↦ Subtype.ext <| by
        change e.symm (a + b, 0) = e.symm (a, 0) + e.symm (b, 0); rw [← map_add]; simp }

end GeneralLaplacian

/-! ### Wheel graph `W_n` -/

section WheelGraph
/-- Every wheel graph `wheelGraph n` is connected. -/
theorem wheelGraph_connected (n : ℕ) : (wheelGraph n).Connected :=
  connected_wheelGraph n

/-- The neighbor finset of the hub `none` in `wheelGraph n` consists of all rim vertices. -/
theorem wheelGraph_neighborFinset_none (n : ℕ) :
    (wheelGraph n).neighborFinset none = Finset.univ.map ⟨some, Option.some_injective _⟩ := by
  ext u; cases u <;> simp

/-- The neighbor finset of a rim vertex `some i` is `{none}` union its `cycleGraph n` neighbors. -/
theorem wheelGraph_neighborFinset_some (n : ℕ) (i : Fin n) :
    (wheelGraph n).neighborFinset (some i) =
      insert none (((cycleGraph n).neighborFinset i).map ⟨some, Option.some_injective _⟩) := by
  ext u; cases u <;> simp

/-- The hub `none` of `wheelGraph n` has degree `n`. -/
@[simp] theorem wheelGraph_degree_none (n : ℕ) : (wheelGraph n).degree none = n := by
  rw [SimpleGraph.degree, wheelGraph_neighborFinset_none, Finset.card_map, Finset.card_univ,
    Fintype.card_fin]

/-- For `n ≥ 3`, every rim vertex `some i` of `wheelGraph n` has degree `3`. -/
theorem wheelGraph_degree_some {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (wheelGraph n).degree (some i) = 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [SimpleGraph.degree, wheelGraph_neighborFinset_some, Finset.card_insert_of_notMem (by simp),
    Finset.card_map, ← SimpleGraph.degree, cycleGraph_degree_three_le]
end WheelGraph

/-! ### Reduced Laplacian and critical group of `W_n` -/

section WheelLaplacian

/-- The reduced Laplacian matrix of `wheelGraph n`, deleting row and column `none`. -/
@[expose] def wheelReducedLaplacian (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  ((wheelGraph n).lapMatrix ℤ).submatrix some some

/-- Definitional equation for `wheelReducedLaplacian`. -/
theorem wheelReducedLaplacian_def (n : ℕ) :
    wheelReducedLaplacian n = ((wheelGraph n).lapMatrix ℤ).submatrix some some := rfl

/-- `wheelReducedLaplacian n` is symmetric. -/
theorem wheelReducedLaplacian_isSymm (n : ℕ) : (wheelReducedLaplacian n).IsSymm := by
  ext i j; exact congrFun (congrFun ((wheelGraph n).isSymm_lapMatrix ℤ) (some i)) (some j)

/-- For `n ≥ 3`, every diagonal entry of `wheelReducedLaplacian n` equals `3`. -/
theorem wheelReducedLaplacian_apply_diag {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    wheelReducedLaplacian n i i = 3 := by
  rw [wheelReducedLaplacian_def, Matrix.submatrix_apply, lapMatrix, Matrix.sub_apply,
    degMatrix, Matrix.diagonal_apply_eq, adjMatrix_apply]; simp [wheelGraph_degree_some hn i]

/-- Off-diagonal adjacent rim entries of `wheelReducedLaplacian n` equal `-1`. -/
theorem wheelReducedLaplacian_apply_of_adj {n : ℕ} {i j : Fin n} (h : (cycleGraph n).Adj i j) :
    wheelReducedLaplacian n i j = -1 := by
  rw [wheelReducedLaplacian_def, Matrix.submatrix_apply, lapMatrix, Matrix.sub_apply,
    degMatrix, Matrix.diagonal_apply_ne _ (by simp [h.ne]), adjMatrix_apply]; simp [h]

/-- Non-adjacent distinct rim entries of `wheelReducedLaplacian n` equal `0`. -/
theorem wheelReducedLaplacian_apply_of_ne_of_not_adj {n : ℕ} {i j : Fin n} (hne : i ≠ j)
    (h : ¬ (cycleGraph n).Adj i j) : wheelReducedLaplacian n i j = 0 := by
  rw [wheelReducedLaplacian_def, Matrix.submatrix_apply, lapMatrix, Matrix.sub_apply,
    degMatrix, Matrix.diagonal_apply_ne _ (by simp [hne]), adjMatrix_apply]; simp [h]

/-- The critical group of `W_n`: the cokernel of `wheelReducedLaplacian n`. -/
abbrev wheelCriticalGroup (n : ℕ) : Type :=
  (Fin n → ℤ) ⧸ LinearMap.range (wheelReducedLaplacian n).mulVecLin

/-- The full integer Laplacian cokernel of `wheelGraph n` splits as `wheelCriticalGroup n × ℤ`. -/
noncomputable def wheelFullCokernelEquiv (n : ℕ) :
    ((Option (Fin n) → ℤ) ⧸ LinearMap.range ((wheelGraph n).lapMatrix ℤ).mulVecLin) ≃+
      wheelCriticalGroup n × ℤ := laplacianCokernelEquivReducedProdInt (wheelGraph n)

/-- `wheelCriticalGroup n` is isomorphic to the torsion subgroup of the full Laplacian cokernel. -/
noncomputable def wheelCriticalGroupEquivTorsion (n : ℕ) :
    wheelCriticalGroup n ≃+
      AddCommGroup.torsion
        ((Option (Fin n) → ℤ) ⧸ LinearMap.range ((wheelGraph n).lapMatrix ℤ).mulVecLin) :=
  reducedCokernelEquivTorsion (wheelGraph n) (wheelGraph_connected n)

/-- For every `n : ℕ`, `wheelReducedLaplacian n` has strictly positive determinant. -/
theorem wheelReducedLaplacian_det_pos (n : ℕ) : 0 < (wheelReducedLaplacian n).det :=
  reducedLaplacian_det_pos (wheelGraph n) (wheelGraph_connected n)

/-- For every `n : ℕ`, `Nat.card (wheelCriticalGroup n)` equals `(wheelReducedLaplacian n).det`. -/
theorem natCard_wheelCriticalGroup_eq_det (n : ℕ) :
    Nat.card (wheelCriticalGroup n) = (wheelReducedLaplacian n).det.natAbs :=
  natCard_reducedCokernel_eq_det (wheelGraph n) (wheelGraph_connected n)

end WheelLaplacian

/-! ### Explicit `2 × 2` presentation via Fibonacci recurrence -/

section TwoByTwoPresentation

/-- The `2 × 2` presentation matrix for the critical group of `wheelGraph n`:
`[[-F_{2n-2} - 1, F_{2n}], [-F_{2n}, F_{2n+2} - 1]]`. -/
@[expose] def wheelTwoByTwo (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(Nat.fib (2 * n - 2) : ℤ) - 1 | 0, 1 => (Nat.fib (2 * n) : ℤ)
    | 1, 0 => -(Nat.fib (2 * n) : ℤ) | 1, 1 => (Nat.fib (2 * n + 2) : ℤ) - 1

/-- Definitional equation for `wheelTwoByTwo`. -/
theorem wheelTwoByTwo_def (n : ℕ) :
    wheelTwoByTwo n = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -(Nat.fib (2 * n - 2) : ℤ) - 1 | 0, 1 => (Nat.fib (2 * n) : ℤ)
      | 1, 0 => -(Nat.fib (2 * n) : ℤ) | 1, 1 => (Nat.fib (2 * n + 2) : ℤ) - 1 := rfl

@[simp, grind =] theorem wheelTwoByTwo_00 (n : ℕ) :
    wheelTwoByTwo n 0 0 = -(Nat.fib (2 * n - 2) : ℤ) - 1 := rfl

@[simp, grind =] theorem wheelTwoByTwo_01 (n : ℕ) :
    wheelTwoByTwo n 0 1 = (Nat.fib (2 * n) : ℤ) := rfl

@[simp, grind =] theorem wheelTwoByTwo_10 (n : ℕ) :
    wheelTwoByTwo n 1 0 = -(Nat.fib (2 * n) : ℤ) := rfl

@[simp, grind =] theorem wheelTwoByTwo_11 (n : ℕ) :
    wheelTwoByTwo n 1 1 = (Nat.fib (2 * n + 2) : ℤ) - 1 := rfl

private theorem fib_even_rec (k : ℕ) :
    (Nat.fib (2 * k + 4) : ℤ) = 3 * (Nat.fib (2 * k + 2) : ℤ) - (Nat.fib (2 * k) : ℤ) := by
  have h1 : Nat.fib (2 * k + 2) = Nat.fib (2 * k) + Nat.fib (2 * k + 1) := Nat.fib_add_two
  have h2 : Nat.fib (2 * k + 3) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := Nat.fib_add_two
  have h3 : Nat.fib (2 * k + 4) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) := Nat.fib_add_two
  omega

private def wheelRecVec : ℕ → (Fin 2 → ℤ)
  | 0 => ![1, 0]
  | k + 1 => ![-(Nat.fib (2 * k) : ℤ), -(Nat.fib (2 * k + 2) : ℤ)]

private theorem wheelRecVec_zero : wheelRecVec 0 = ![1, 0] := rfl

private theorem wheelRecVec_one : wheelRecVec 1 = ![0, -1] := by ext i; fin_cases i <;> decide

private theorem wheelRecVec_rec (k : ℕ) :
    (3 : ℤ) • wheelRecVec (k + 1) - wheelRecVec k - wheelRecVec (k + 2) = 0 := by
  cases k with
  | zero => ext i; fin_cases i <;> decide
  | succ m =>
    ext i; fin_cases i <;> dsimp [wheelRecVec]
    · rw [show 2 * (m + 1) = 2 * m + 2 by omega, show 2 * (m + 2) = 2 * m + 4 by omega]
      linarith [fib_even_rec m]
    · rw [show 2 * (m + 1) + 2 = 2 * m + 4 by omega, show 2 * (m + 2) + 2 = 2 * m + 6 by omega]
      linarith [show (Nat.fib (2 * m + 6) : ℤ) = 3 * Nat.fib (2 * m + 4) - Nat.fib (2 * m + 2) by
        simpa [Nat.mul_add, Nat.add_assoc] using fib_even_rec (m + 1)]

private theorem wheelRecVec_sub_zero_eq_col0 (m : ℕ) :
    wheelRecVec (m + 1) - wheelRecVec 0 = wheelTwoByTwo (m + 1) *ᵥ ![1, 0] := by
  ext i; fin_cases i
  · simp [wheelRecVec, wheelTwoByTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      show 2 * (m + 1) - 2 = 2 * m by omega]
  · simp [wheelRecVec, wheelTwoByTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      show 2 * (m + 1) = 2 * m + 2 by omega]

private theorem wheelRecVec_boundary_zero (m : ℕ) :
    (3 : ℤ) • wheelRecVec 0 - wheelRecVec (m + 1) - wheelRecVec 1 =
      wheelTwoByTwo (m + 2) *ᵥ ![-3, -1] := by
  have h1 : (Nat.fib (2 * m + 6) : ℤ) = 3 * Nat.fib (2 * m + 4) - Nat.fib (2 * m + 2) := by
    simpa [Nat.mul_add, Nat.add_assoc] using fib_even_rec (m + 1)
  ext i; fin_cases i <;>
    simp only [wheelRecVec, wheelTwoByTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, Nat.fib_zero, zero_add, Nat.fib_two, Nat.cast_zero,
      Nat.cast_one, mul_zero, Fin.reduceFinMk]
  · rw [show 2 * (m + 2) - 2 = 2 * m + 2 by omega, show 2 * (m + 2) = 2 * m + 4 by omega]
    linarith [fib_even_rec m]
  · rw [show 2 * (m + 2) = 2 * m + 4 by omega, show 2 * m + 4 + 2 = 2 * m + 6 by omega]; linarith

private theorem wheelReducedLaplacian_mulVec_single {m : ℕ} (j : Fin (m + 3)) :
    wheelReducedLaplacian (m + 3) *ᵥ Pi.single j 1 =
      (3 : ℤ) • Pi.single j 1 - Pi.single (j - 1) 1 - Pi.single (j + 1) 1 := by
  have h1 : (1 : Fin (m + 3)) ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp at this
  have h2 : (2 : Fin (m + 3)) ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_two] at this; omega
  have hne1 : j - 1 ≠ j := fun h ↦ h1 (by simpa [sub_sub_cancel] using congrArg (j - ·) h)
  have hne2 : j + 1 ≠ j := fun h ↦ h1 (by simpa using congrArg (· - j) h)
  have hne12 : j - 1 ≠ j + 1 := fun h ↦ h2 <|
    (show (1 : Fin (m + 3)) + 1 = 2 from rfl) ▸
      (show (j + 1) - (j - 1) = 1 + 1 by abel) ▸ sub_eq_zero.mpr h.symm
  ext i; simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, col_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; rw [wheelReducedLaplacian_apply_diag (by omega), Pi.single_eq_same,
      Pi.single_eq_of_ne hne1.symm, Pi.single_eq_of_ne hne2.symm]; norm_num
  · by_cases hi1 : i = j - 1
    · subst hi1; rw [wheelReducedLaplacian_apply_of_adj (by rw [cycleGraph_adj]; right; abel),
        Pi.single_eq_of_ne hne1, Pi.single_eq_same, Pi.single_eq_of_ne hne12]; norm_num
    · by_cases hi2 : i = j + 1
      · subst hi2; rw [wheelReducedLaplacian_apply_of_adj (by rw [cycleGraph_adj]; left; abel),
          Pi.single_eq_of_ne hne2, Pi.single_eq_of_ne hne12.symm, Pi.single_eq_same]; norm_num
      · have hnot : ¬ (cycleGraph (m + 3)).Adj i j := fun hadj ↦ by
          rcases cycleGraph_adj.mp hadj with h | h
          · exact hi2 (by rw [← h]; abel)
          · exact hi1 (by rw [← h]; abel)
        rw [wheelReducedLaplacian_apply_of_ne_of_not_adj hij hnot, Pi.single_eq_of_ne hij,
          Pi.single_eq_of_ne hi1, Pi.single_eq_of_ne hi2]; norm_num

private theorem fin_sub_one_val {m : ℕ} (j : Fin (m + 3)) :
    (j - 1).val = if j.val = 0 then m + 2 else j.val - 1 := by
  by_cases h : j.val = 0
  · have hj : j = 0 := Fin.ext h; subst hj; simp [Fin.val_neg']
  · simp only [h, ↓reduceIte]; exact Fin.val_sub_one_of_ne_zero fun h0 ↦ h (congrArg Fin.val h0)

private theorem fin_add_one_val {m : ℕ} (j : Fin (m + 3)) :
    (j + 1).val = if j.val = m + 2 then 0 else j.val + 1 := by
  rw [Fin.val_add, Fin.val_one']
  by_cases h : j.val = m + 2
  · simp [h]
  · simp [h, Nat.mod_eq_of_lt (by omega : j.val + 1 < m + 3)]

private def wheelCriticalGroupEquivTwoByTwoAux (m : ℕ) :
    wheelCriticalGroup (m + 3) ≃+
      (Fin 2 → ℤ) ⧸ LinearMap.range (wheelTwoByTwo (m + 3)).mulVecLin := by
  let Lr := wheelReducedLaplacian (m + 3); let M := wheelTwoByTwo (m + 3)
  let e0 : Fin (m + 3) := ⟨0, by omega⟩; let e1 : Fin (m + 3) := ⟨1, by omega⟩
  let φ : (Fin (m + 3) → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
    { toFun := fun v ↦ ∑ i, v i • wheelRecVec i.val
      map_add' := fun u v ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  let ψ : (Fin 2 → ℤ) →ₗ[ℤ] (Fin (m + 3) → ℤ) :=
    { toFun := fun w ↦ w 0 • Pi.single e0 1 - w 1 • Pi.single e1 1
      map_add' := fun u v ↦ by ext i; simp [Pi.add_apply]; ring
      map_smul' := fun r w ↦ by ext i; simp [Pi.smul_apply]; ring }
  have hφ_s : ∀ j, φ (Pi.single j 1) = wheelRecVec j.val := fun j ↦ by
    change ∑ i, (Pi.single j (1 : ℤ) : Fin (m + 3) → ℤ) i • wheelRecVec i.val = _
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij]) (by simp)]; simp
  have hφψ : ∀ w, φ (ψ w) = w := fun w ↦ by
    change φ (w 0 • Pi.single e0 1 - w 1 • Pi.single e1 1) = w
    rw [map_sub, map_smul, map_smul, hφ_s e0, hφ_s e1]
    ext i; fin_cases i <;> simp [e0, e1, wheelRecVec_zero, wheelRecVec_one]
  have hφ_col : ∀ j, φ (Lr *ᵥ Pi.single j 1) =
      (3 : ℤ) • wheelRecVec j.val - wheelRecVec (j - 1).val - wheelRecVec (j + 1).val := fun j ↦ by
    rw [wheelReducedLaplacian_mulVec_single j, map_sub, map_sub, map_smul, hφ_s, hφ_s, hφ_s]
  have hcol_l : φ (Lr *ᵥ Pi.single ⟨m + 2, by omega⟩ 1) = M *ᵥ ![1, 0] := by
    rw [hφ_col, fin_sub_one_val, fin_add_one_val]
    simp only [show m + 2 ≠ 0 by omega, ↓reduceIte, show m + 2 - 1 = m + 1 by omega]
    rw [← wheelRecVec_sub_zero_eq_col0 (m + 2),
      show (3 : ℤ) • wheelRecVec (m + 2) - wheelRecVec (m + 1) - wheelRecVec 0 =
        ((3 : ℤ) • wheelRecVec (m + 2) - wheelRecVec (m + 1) - wheelRecVec (m + 3)) +
          (wheelRecVec (m + 3) - wheelRecVec 0) by abel, wheelRecVec_rec (m + 1), zero_add]
  have hcol_0 : φ (Lr *ᵥ Pi.single e0 1) = M *ᵥ ![-3, -1] := by
    rw [hφ_col, fin_sub_one_val, fin_add_one_val]
    simp only [show e0.val = 0 from rfl, ↓reduceIte, show (0 : ℕ) ≠ m + 2 by omega, zero_add]
    exact wheelRecVec_boundary_zero (m + 1)
  have hφ_rng : ∀ x, φ (Lr *ᵥ x) ∈ LinearMap.range M.mulVecLin := fun x ↦ by
    rw [show x = ∑ j, x j • Pi.single j 1 from funext fun i ↦ by
      simp [Finset.sum_apply, Pi.single_apply], Matrix.mulVec_sum, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ by
      rw [Matrix.mulVec_smul, map_smul]; refine Submodule.smul_mem _ _ ?_
      by_cases hj0 : j.val = 0
      · rw [show j = e0 from Fin.ext hj0, hcol_0]; exact ⟨![-3, -1], rfl⟩
      · by_cases hjl : j.val = m + 2
        · rw [show j = ⟨m + 2, by omega⟩ from Fin.ext hjl, hcol_l]; exact ⟨![1, 0], rfl⟩
        · rw [hφ_col, fin_sub_one_val, fin_add_one_val]; simp only [hj0, hjl, ↓reduceIte]
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j.val by omega)
          rw [show j.val = k + 1 by omega, show k + 1 - 1 = k by omega,
            show k + 1 + 1 = k + 2 by omega, wheelRecVec_rec k]; exact Submodule.zero_mem _
  have hψφ_b : ∀ k, (hk : k < m + 3) →
      ψ (wheelRecVec k) - Pi.single ⟨k, hk⟩ 1 ∈ LinearMap.range Lr.mulVecLin := fun k ↦ by
    induction k using Nat.twoStepInduction with
    | zero =>
      intro hk; rw [show ψ (wheelRecVec 0) = Pi.single e0 1 from funext fun i ↦ by
        simp [ψ, wheelRecVec_zero], show (⟨0, hk⟩ : Fin (m + 3)) = e0 from rfl, sub_self]
      exact Submodule.zero_mem _
    | one =>
      intro hk; rw [show ψ (wheelRecVec 1) = Pi.single e1 1 from funext fun i ↦ by
        simp [ψ, wheelRecVec_one], show (⟨1, hk⟩ : Fin (m + 3)) = e1 from rfl, sub_self]
      exact Submodule.zero_mem _
    | more k ih0 ih1 =>
      intro hk; let j : Fin (m + 3) := ⟨k + 1, by omega⟩
      have hcol : Lr *ᵥ Pi.single j 1 =
          (3 : ℤ) • Pi.single j 1 - Pi.single ⟨k, by omega⟩ 1 - Pi.single ⟨k + 2, hk⟩ 1 := by
        rw [wheelReducedLaplacian_mulVec_single j,
          show j - 1 = ⟨k, by omega⟩ from Fin.ext (by rw [fin_sub_one_val]; simp [j]),
          show j + 1 = ⟨k + 2, hk⟩ from Fin.ext (by
            rw [fin_add_one_val]; simp only [show j.val ≠ m + 2 by dsimp [j]; omega, ↓reduceIte]
            rfl)]
      rw [show ψ (wheelRecVec (k + 2)) - Pi.single ⟨k + 2, hk⟩ 1 =
          (3 : ℤ) • (ψ (wheelRecVec (k + 1)) - Pi.single ⟨k + 1, by omega⟩ 1) -
            (ψ (wheelRecVec k) - Pi.single ⟨k, by omega⟩ 1) + Lr *ᵥ Pi.single j 1 by
        rw [(sub_eq_zero.mp (wheelRecVec_rec k)).symm, map_sub, map_smul, hcol]; dsimp [j]; abel]
      exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ (ih1 (by omega)))
        (ih0 (by omega))) ⟨Pi.single j 1, rfl⟩
  have hψφ : ∀ v, ψ (φ v) - v ∈ LinearMap.range Lr.mulVecLin := fun v ↦ by
    rw [show ψ (φ v) - v = ∑ i, v i • (ψ (wheelRecVec i.val) - Pi.single i 1) by
      conv_lhs => rw [show v = ∑ i, v i • Pi.single i 1 from funext fun t ↦ by
        simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, hφ_s i, smul_sub]]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hψφ_b i.val i.isLt)
  have hψ_rng : ∀ w, ψ (M *ᵥ w) ∈ LinearMap.range Lr.mulVecLin := fun w ↦ by
    have h0 : ψ (M *ᵥ ![1, 0]) ∈ LinearMap.range Lr.mulVecLin := by
      rw [← hcol_l]; simpa using Submodule.add_mem _
        (hψφ (Lr *ᵥ Pi.single ⟨m + 2, by omega⟩ 1)) ⟨Pi.single ⟨m + 2, by omega⟩ 1, rfl⟩
    have h1 : ψ (M *ᵥ ![-3, -1]) ∈ LinearMap.range Lr.mulVecLin := by
      rw [← hcol_0]; simpa using Submodule.add_mem _ (hψφ (Lr *ᵥ Pi.single e0 1))
        ⟨Pi.single e0 1, rfl⟩
    rw [show w = (w 0 - 3 * w 1) • ![1, 0] + (-w 1) • ![-3, -1] from funext fun i ↦ by
        fin_cases i <;> simp; ring,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, map_add, map_smul, map_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)
  let fwd := Submodule.mapQ (LinearMap.range Lr.mulVecLin) (LinearMap.range M.mulVecLin) φ
    fun _ ⟨u, hu⟩ ↦ hu ▸ hφ_rng u
  let bwd := Submodule.mapQ (LinearMap.range M.mulVecLin) (LinearMap.range Lr.mulVecLin) ψ
    fun _ ⟨u, hu⟩ ↦ hu ▸ hψ_rng u
  exact
    { toFun := fwd, invFun := bwd, map_add' := fwd.map_add
      left_inv := fun q ↦ Quotient.inductionOn q fun v ↦ (Submodule.Quotient.eq _).mpr (hψφ v)
      right_inv := fun q ↦ Quotient.inductionOn q fun w ↦ by
        change Submodule.Quotient.mk (φ (ψ w)) = Submodule.Quotient.mk w; rw [hφψ w] }

/-- For all `n ≥ 3`, `wheelCriticalGroup n` admits the explicit `2 × 2` presentation
`(Fin 2 → ℤ) ⧸ LinearMap.range (wheelTwoByTwo n).mulVecLin`. -/
def wheelCriticalGroupEquivTwoByTwo {n : ℕ} (hn : 3 ≤ n) :
    wheelCriticalGroup n ≃+ (Fin 2 → ℤ) ⧸ LinearMap.range (wheelTwoByTwo n).mulVecLin :=
  (show (n - 3) + 3 = n by omega) ▸ wheelCriticalGroupEquivTwoByTwoAux (n - 3)

end TwoByTwoPresentation

/-! ### Fibonacci--Lucas identities and unimodular factorization -/

section FibLucasIdentities

private theorem lucas_eq_two_mul_fib_succ_sub (n : ℕ) :
    (Nat.lucas n : ℤ) = 2 * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ)) (Nat.two_mul_fib_succ n); push_cast at h; linarith

private theorem fib_two_mul_add_two (n : ℕ) :
    (Nat.fib (2 * n + 2) : ℤ) = (Nat.fib (n + 1) : ℤ) * (Nat.lucas (n + 1) : ℤ) := by
  have h := Nat.fib_two_mul_eq_fib_mul_lucas (n + 1)
  rw [show 2 * (n + 1) = 2 * n + 2 by omega] at h; exact_mod_cast h

private theorem lucas_add_two_int (k : ℕ) :
    (Nat.lucas (k + 2) : ℤ) = Nat.lucas k + Nat.lucas (k + 1) := by
  exact_mod_cast Nat.lucas_add_two k

/-- Fibonacci--Lucas product identity: `F_{n+2} * L_n = F_{2n+2} + (-1)^n` in `ℤ`. -/
theorem fib_add_two_mul_lucas (n : ℕ) :
    (Nat.fib (n + 2) : ℤ) * (Nat.lucas n : ℤ) = (Nat.fib (2 * n + 2) : ℤ) + (-1 : ℤ) ^ n := by
  have hLn1 : (Nat.lucas (n + 1) : ℤ) = 2 * Nat.fib (n + 2) - Nat.fib (n + 1) := by
    simpa [Nat.add_assoc] using lucas_eq_two_mul_fib_succ_sub (n + 1)
  have hcass := Nat.fib_add_two_mul_fib_sub_sq n
  have hpow : (-1 : ℤ) ^ (n + 1) = -((-1 : ℤ) ^ n) := by rw [pow_succ]; ring
  rw [fib_two_mul_add_two n, lucas_eq_two_mul_fib_succ_sub n, hLn1]; linarith

/-- Complementary Fibonacci--Lucas product identity: `F_n * L_{n+2} = F_{2n+2} - (-1)^n` in `ℤ`. -/
theorem fib_mul_lucas_add_two (n : ℕ) :
    (Nat.fib n : ℤ) * (Nat.lucas (n + 2) : ℤ) = (Nat.fib (2 * n + 2) : ℤ) - (-1 : ℤ) ^ n := by
  have hF2 : (Nat.fib (n + 2) : ℤ) = Nat.fib n + Nat.fib (n + 1) := by
    exact_mod_cast Nat.fib_add_two (n := n)
  have hLn1 : (Nat.lucas (n + 1) : ℤ) = 2 * Nat.fib (n + 2) - Nat.fib (n + 1) := by
    simpa [Nat.add_assoc] using lucas_eq_two_mul_fib_succ_sub (n + 1)
  linarith [fib_add_two_mul_lucas n,
    show (Nat.fib n : ℤ) * Nat.lucas (n + 2) + Nat.fib (n + 2) * Nat.lucas n =
      2 * (Nat.fib (2 * n + 2) : ℤ) by
      rw [lucas_add_two_int n, fib_two_mul_add_two n, hLn1, lucas_eq_two_mul_fib_succ_sub n,
        hF2]; ring]

private theorem lucas_cassini (m : ℕ) :
    (Nat.lucas (m + 1) : ℤ) ^ 2 - Nat.lucas m * Nat.lucas (m + 1) - (Nat.lucas m : ℤ) ^ 2 =
      -5 * (-1 : ℤ) ^ m := by
  induction m with
  | zero => rw [Nat.lucas_zero, Nat.lucas_one]; norm_num
  | succ m ih =>
    rw [show m + 1 + 1 = m + 2 from rfl, lucas_add_two_int m, pow_succ (-1 : ℤ) m]; linarith [show
      ((Nat.lucas m : ℤ) + Nat.lucas (m + 1)) ^ 2 -
        Nat.lucas (m + 1) * (Nat.lucas m + Nat.lucas (m + 1)) - (Nat.lucas (m + 1) : ℤ) ^ 2 =
      -((Nat.lucas (m + 1) : ℤ) ^ 2 - Nat.lucas m * Nat.lucas (m + 1) - (Nat.lucas m : ℤ) ^ 2) by
        ring]

/-- Lucas--Catalan identity at step `2`: `L_n^2 - L_{n-2} * L_{n+2} = -5 * (-1)^n` for `n ≥ 2`. -/
theorem lucas_sq_sub_lucas_add_two_mul_lucas_sub_two {n : ℕ} (hn : 2 ≤ n) :
    (Nat.lucas n : ℤ) ^ 2 - (Nat.lucas (n - 2) : ℤ) * (Nat.lucas (n + 2) : ℤ) =
      -5 * (-1 : ℤ) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 - 2 = m by omega, show m + 2 + 2 = m + 4 by omega,
    show (-1 : ℤ) ^ (m + 2) = (-1 : ℤ) ^ m by rw [pow_add]; ring,
    lucas_add_two_int (m + 2), lucas_add_two_int (m + 1), lucas_add_two_int m, ← lucas_cassini m]
  ring

private def wheelFactor (s : ℕ → ℕ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(s (n - 2) : ℤ) | 0, 1 => (s n : ℤ)
    | 1, 0 => -(s n : ℤ) | 1, 1 => (s (n + 2) : ℤ)

private theorem wheelTwoByTwo_eq_lucas_smul_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    wheelTwoByTwo n = (Nat.lucas n : ℤ) • wheelFactor Nat.fib n := by
  have hodd2 : Odd (n - 2) := by rcases hodd with ⟨k, rfl⟩; exact ⟨k - 1, by omega⟩
  have ha := fib_mul_lucas_add_two (n - 2)
  rw [show n - 2 + 2 = n by omega, show 2 * (n - 2) + 2 = 2 * n - 2 by omega,
    hodd2.neg_one_pow] at ha
  have hb : (Nat.fib (2 * n) : ℤ) = Nat.fib n * Nat.lucas n := by
    exact_mod_cast Nat.fib_two_mul_eq_fib_mul_lucas n
  have hd := fib_add_two_mul_lucas n; rw [hodd.neg_one_pow] at hd
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [wheelTwoByTwo, wheelFactor, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] <;>
    linarith

private theorem wheelOddFactor_det {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    (wheelFactor Nat.fib n).det = -1 := by
  have hodd2 : Odd (n - 2) := by rcases hodd with ⟨k, rfl⟩; exact ⟨k - 1, by omega⟩
  rw [Matrix.det_fin_two]; simp only [wheelFactor, Matrix.of_apply]
  have hcat := Nat.fib_sq_sub_fib_add_mul_fib_sub (n := n) (r := 2) hn
  rw [hodd2.neg_one_pow, show (Nat.fib 2 : ℤ) = 1 from rfl] at hcat; linarith

private theorem wheelTwoByTwo_eq_fib_smul_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    wheelTwoByTwo n = (Nat.fib n : ℤ) • wheelFactor Nat.lucas n := by
  have hev2 : Even (n - 2) := by rcases heven with ⟨k, rfl⟩; exact ⟨k - 1, by omega⟩
  have ha := fib_add_two_mul_lucas (n - 2)
  rw [show n - 2 + 2 = n by omega, show 2 * (n - 2) + 2 = 2 * n - 2 by omega,
    hev2.neg_one_pow] at ha
  have hb : (Nat.fib (2 * n) : ℤ) = Nat.fib n * Nat.lucas n := by
    exact_mod_cast Nat.fib_two_mul_eq_fib_mul_lucas n
  have hd := fib_mul_lucas_add_two n; rw [heven.neg_one_pow] at hd
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [wheelTwoByTwo, wheelFactor, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] <;>
    linarith

private theorem wheelEvenFactor_det {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (wheelFactor Nat.lucas n).det = -5 := by
  rw [Matrix.det_fin_two]; simp only [wheelFactor, Matrix.of_apply]
  have h := lucas_sq_sub_lucas_add_two_mul_lucas_sub_two hn; rw [heven.neg_one_pow] at h; linarith

/-- For every `n ≥ 2`, the determinant of `wheelTwoByTwo n` equals `-(L_{2n} - 2)`. -/
theorem wheelTwoByTwo_det {n : ℕ} (hn : 2 ≤ n) :
    (wheelTwoByTwo n).det = -((Nat.lucas (2 * n) : ℤ) - 2) := by
  have hL2 := Nat.lucas_two_mul_intCast n
  rcases Nat.even_or_odd n with heven | hodd
  · rw [wheelTwoByTwo_eq_fib_smul_even hn heven, Matrix.det_smul, Fintype.card_fin,
      wheelEvenFactor_det hn heven]
    have hnorm := Nat.lucas_sq_sub_five_mul_fib_sq n; rw [heven.neg_one_pow] at hL2 hnorm; linarith
  · rw [wheelTwoByTwo_eq_lucas_smul_odd hn hodd, Matrix.det_smul, Fintype.card_fin,
      wheelOddFactor_det hn hodd]; rw [hodd.neg_one_pow] at hL2; linarith

end FibLucasIdentities

/-! ### Unimodular cokernel reduction and Biggs's classification -/

section BiggsClassification

private def cokernelEquivOfUnitMul {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (P Q : Matrix (Fin 2) (Fin 2) ℤ) (hP : IsUnit P.det) (hQ : IsUnit Q.det) (h : P * A * Q = B) :
    ((Fin 2 → ℤ) ⧸ LinearMap.range A.mulVecLin) ≃+
      ((Fin 2 → ℤ) ⧸ LinearMap.range B.mulVecLin) := by
  let Pinv := P.det • P.adjugate; let Qinv := Q.det • Q.adjugate
  have hPs : P.det * P.det = 1 := by rcases Int.isUnit_iff.mp hP with e | e <;> simp [e]
  have hQs : Q.det * Q.det = 1 := by rcases Int.isUnit_iff.mp hQ with e | e <;> simp [e]
  have hPL : Pinv * P = 1 := by
    simp only [Pinv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hPs, one_smul]
  have hPR : P * Pinv = 1 := by
    simp only [Pinv, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hPs, one_smul]
  have hQR : Q * Qinv = 1 := by
    simp only [Qinv, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hQs, one_smul]
  let fwd := Submodule.mapQ (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
    P.mulVecLin fun x ⟨u, hu⟩ ↦ ⟨Qinv *ᵥ u, by
      change B *ᵥ (Qinv *ᵥ u) = P *ᵥ x
      rw [← hu, Matrix.mulVecLin_apply, ← h, Matrix.mulVec_mulVec, Matrix.mul_assoc, hQR,
        Matrix.mul_one, ← Matrix.mulVec_mulVec]⟩
  let bwd := Submodule.mapQ (LinearMap.range B.mulVecLin) (LinearMap.range A.mulVecLin)
    Pinv.mulVecLin fun y ⟨w, hw⟩ ↦ ⟨Q *ᵥ w, by
      change A *ᵥ (Q *ᵥ w) = Pinv *ᵥ y
      rw [← hw, Matrix.mulVecLin_apply, ← h, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc Pinv, ← Matrix.mul_assoc Pinv, hPL, Matrix.one_mul]⟩
  exact
    { toFun := fwd, invFun := bwd, map_add' := fwd.map_add
      left_inv := fun q ↦ Quotient.inductionOn q fun v ↦ by
        change Submodule.Quotient.mk (Pinv *ᵥ (P *ᵥ v)) = Submodule.Quotient.mk v
        rw [Matrix.mulVec_mulVec, hPL, Matrix.one_mulVec]
      right_inv := fun q ↦ Quotient.inductionOn q fun v ↦ by
        change Submodule.Quotient.mk (P *ᵥ (Pinv *ᵥ v)) = Submodule.Quotient.mk v
        rw [Matrix.mulVec_mulVec, hPR, Matrix.one_mulVec] }

private noncomputable def cokernelDiagonalTwoEquiv (a b : ℤ) :
    ((Fin 2 → ℤ) ⧸ LinearMap.range (Matrix.diagonal ![a, b]).mulVecLin) ≃+
      ZMod a.natAbs × ZMod b.natAbs := by
  let f : (Fin 2 → ℤ) →ₗ[ℤ] (ZMod a.natAbs × ZMod b.natAbs) :=
    { toFun := fun v ↦ ((v 0 : ZMod a.natAbs), (v 1 : ZMod b.natAbs))
      map_add' := fun u v ↦ by simp
      map_smul' := fun r v ↦ by ext <;> simp [zsmul_eq_mul] }
  have hsurj : Function.Surjective f := fun ⟨x, y⟩ ↦ by
    obtain ⟨u, rfl⟩ := ZMod.intCast_surjective x; obtain ⟨v, rfl⟩ := ZMod.intCast_surjective y
    exact ⟨![u, v], rfl⟩
  have hker : LinearMap.range (Matrix.diagonal ![a, b]).mulVecLin = LinearMap.ker f := by
    ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, LinearMap.mem_ker, Prod.ext_iff,
      Prod.fst_zero, Prod.snd_zero, f, LinearMap.coe_mk, AddHom.coe_mk,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_natAbs, abs_dvd]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨⟨w 0, by rw [← hw]; simp [Matrix.mulVec_diagonal]⟩,
        ⟨w 1, by rw [← hw]; simp [Matrix.mulVec_diagonal]⟩⟩,
      fun ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ ↦
        ⟨![u, w], funext fun i ↦ by fin_cases i <;> simp [Matrix.mulVec_diagonal, hu, hw]⟩⟩
  exact ((Submodule.quotEquivOfEq _ _ hker).trans (f.quotKerEquivOfSurjective hsurj)).toAddEquiv

/-- **Biggs's Theorem (odd case).** For odd `n ≥ 3`, the critical group of the wheel graph
`W_n` is isomorphic to `ZMod (Nat.lucas n) × ZMod (Nat.lucas n)`. -/
noncomputable def wheelCriticalGroupEquivOdd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    wheelCriticalGroup n ≃+ ZMod (Nat.lucas n) × ZMod (Nat.lucas n) := by
  let U := wheelFactor Nat.fib n; let Uinv : Matrix (Fin 2) (Fin 2) ℤ := (-1 : ℤ) • U.adjugate
  have hUU : U * Uinv = 1 := by
    simp [Uinv, show U * U.adjugate = (-1 : ℤ) • 1 by
      rw [Matrix.mul_adjugate, wheelOddFactor_det (by omega) hodd]]
  have hinv : IsUnit Uinv.det :=
    IsUnit.of_mul_eq_one_right U.det (by rw [← Matrix.det_mul, hUU, Matrix.det_one])
  have heq : (1 : Matrix (Fin 2) (Fin 2) ℤ) * wheelTwoByTwo n * Uinv =
      Matrix.diagonal ![(Nat.lucas n : ℤ), (Nat.lucas n : ℤ)] := by
    rw [Matrix.one_mul, wheelTwoByTwo_eq_lucas_smul_odd (by omega) hodd, Matrix.smul_mul, hUU]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  exact (Int.natAbs_natCast (Nat.lucas n)) ▸ (((wheelCriticalGroupEquivTwoByTwo hn).trans
    (cokernelEquivOfUnitMul 1 Uinv (by simp) hinv heq)).trans
    (cokernelDiagonalTwoEquiv (Nat.lucas n : ℤ) (Nat.lucas n : ℤ)))

/-- **Biggs's Theorem (even case).** For even `n ≥ 3` (equivalently `n ≥ 4`), the critical group
of the wheel graph `W_n` is isomorphic to `ZMod (Nat.fib n) × ZMod (5 * Nat.fib n)`. -/
noncomputable def wheelCriticalGroupEquivEven {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    wheelCriticalGroup n ≃+ ZMod (Nat.fib n) × ZMod (5 * Nat.fib n) := by
  let K := wheelFactor Nat.lucas n; let D : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![1, -5]
  have hKdet : K.det = -5 := wheelEvenFactor_det (by omega) heven
  have hDdet : D.det = -5 := by simp [D, Matrix.det_diagonal, Fin.prod_univ_two]
  have hdvd : ∀ e : ℤ, (∀ i j, e ∣ K i j) ↔ ∀ i j, e ∣ D i j := fun e ↦
    ⟨fun h i j ↦ by
      have habs : e.natAbs * e.natAbs ∣ 5 := by
        simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr (show e * e ∣ -5 by
          rw [← hKdet, Matrix.det_fin_two]
          exact dvd_sub (mul_dvd_mul (h 0 0) (h 1 1)) (mul_dvd_mul (h 0 1) (h 1 0)))
      have hpos : 1 ≤ e.natAbs := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at habs
      have hle : e.natAbs ≤ 2 := by nlinarith [Nat.le_of_dvd (by decide) habs]
      have he1 : e.natAbs = 1 := by interval_cases e.natAbs; (· rfl); (· norm_num at habs)
      exact (Int.isUnit_iff_natAbs_eq.mpr he1).dvd,
     fun h i j ↦ dvd_trans (by simpa [D] using h 0 0 : e ∣ 1) (one_dvd _)⟩
  have hex := Matrix.exists_SL_mul_mul_eq_of_det_eq_of_dvd_iff (A := K) (B := D)
    (by omega) (by omega) hdvd
  let P := Classical.choose hex; let Q := Classical.choose (Classical.choose_spec hex)
  have hmul : (P : Matrix (Fin 2) (Fin 2) ℤ) * wheelTwoByTwo n * (Q : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.diagonal ![(Nat.fib n : ℤ), -5 * (Nat.fib n : ℤ)] := by
    rw [wheelTwoByTwo_eq_fib_smul_even (by omega) heven, Matrix.mul_smul, Matrix.smul_mul,
      Classical.choose_spec (Classical.choose_spec hex)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.diagonal]; ring
  exact (((wheelCriticalGroupEquivTwoByTwo hn).trans
    (cokernelEquivOfUnitMul P Q (by simp [P.prop]) (by simp [Q.prop]) hmul)).trans
    (cokernelDiagonalTwoEquiv (Nat.fib n : ℤ) (-5 * (Nat.fib n : ℤ)))).trans
    (AddEquiv.prodCongr (Int.natAbs_natCast _ ▸ AddEquiv.refl _)
      ((show (-5 * (Nat.fib n : ℤ)).natAbs = 5 * Nat.fib n by
        rw [Int.natAbs_mul, Int.natAbs_natCast]; rfl) ▸ AddEquiv.refl _))

private theorem two_le_lucas_two_mul {n : ℕ} (hn : 3 ≤ n) : 2 ≤ Nat.lucas (2 * n) := by
  have h := Nat.lucas_strictMonoOn (by norm_num : 1 ≤ 2) (by omega : 1 ≤ 2 * n) (by omega)
  rw [Nat.lucas_two] at h; omega

/-- **Biggs's Order Formula.** For all `n ≥ 3`, `Nat.card (wheelCriticalGroup n) = L_{2n} - 2`. -/
theorem natCard_wheelCriticalGroup {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (wheelCriticalGroup n) = Nat.lucas (2 * n) - 2 := by
  have h2 := two_le_lucas_two_mul hn; have hL2 := Nat.lucas_two_mul_intCast n
  rcases Nat.even_or_odd n with heven | hodd
  · rw [Nat.card_congr (wheelCriticalGroupEquivEven hn heven).toEquiv, Nat.card_prod,
      Nat.card_zmod, Nat.card_zmod]
    have hnorm := Nat.lucas_sq_sub_five_mul_fib_sq n
    rw [heven.neg_one_pow] at hL2 hnorm; zify [h2]; nlinarith
  · rw [Nat.card_congr (wheelCriticalGroupEquivOdd hn hodd).toEquiv, Nat.card_prod, Nat.card_zmod]
    rw [hodd.neg_one_pow] at hL2; zify [h2]; nlinarith

/-- For all `n ≥ 3`, `(wheelReducedLaplacian n).det = (Nat.lucas (2 * n) : ℤ) - 2`. -/
theorem wheelReducedLaplacian_det {n : ℕ} (hn : 3 ≤ n) :
    (wheelReducedLaplacian n).det = (Nat.lucas (2 * n) : ℤ) - 2 := by
  have hpos := wheelReducedLaplacian_det_pos n; have hcard := natCard_wheelCriticalGroup_eq_det n
  rw [natCard_wheelCriticalGroup hn] at hcard
  have hz := congrArg (Nat.cast (R := ℤ)) hcard.symm
  rw [Int.natAbs_of_nonneg hpos.le, Nat.cast_sub (two_le_lucas_two_mul hn)] at hz; simpa using hz

/-- The direct product `ZMod d × ZMod m` is cyclic if and only if `d` and `m` are coprime. -/
theorem isAddCyclic_zmod_prod_iff (d m : ℕ) :
    IsAddCyclic (ZMod d × ZMod m) ↔ Nat.Coprime d m := by
  rw [AddGroup.isAddCyclic_prod_iff, Nat.card_zmod, Nat.card_zmod]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨inferInstance, inferInstance, h⟩⟩

/-- Whenever `2 ≤ Nat.gcd d m`, the direct product `ZMod d × ZMod m` is not cyclic. -/
theorem not_isAddCyclic_zmod_prod_of_two_le_gcd {d m : ℕ} (h : 2 ≤ Nat.gcd d m) :
    ¬ IsAddCyclic (ZMod d × ZMod m) := by rw [isAddCyclic_zmod_prod_iff, Nat.Coprime]; omega

/-- Whenever `2 ≤ d`, `ZMod d × ZMod (k * d)` is not cyclic for any `k : ℕ`. -/
theorem not_isAddCyclic_zmod_prod_mul {d k : ℕ} (hd : 2 ≤ d) :
    ¬ IsAddCyclic (ZMod d × ZMod (k * d)) :=
  not_isAddCyclic_zmod_prod_of_two_le_gcd (by rw [Nat.gcd_eq_left (dvd_mul_left d k)]; exact hd)

private theorem lucas_three_eq : Nat.lucas 3 = 4 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]

private theorem lucas_four_eq : Nat.lucas 4 = 7 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, Nat.lucas_add_two, Nat.lucas_two, lucas_three_eq]

private theorem lucas_six_eq : Nat.lucas 6 = 18 := by
  have h := Nat.lucas_two_mul_intCast 3
  rw [show (2 * 3 : ℕ) = 6 from rfl, (by decide : Odd 3).neg_one_pow, lucas_three_eq] at h; omega

private theorem lucas_eight_eq : Nat.lucas 8 = 47 := by
  have h := Nat.lucas_two_mul_intCast 4
  rw [show (2 * 4 : ℕ) = 8 from rfl, (by decide : Even 4).neg_one_pow, lucas_four_eq] at h; omega

private theorem lucas_twelve_eq : Nat.lucas 12 = 322 := by
  have h := Nat.lucas_two_mul_intCast 6
  rw [show (2 * 6 : ℕ) = 12 from rfl, (by decide : Even 6).neg_one_pow, lucas_six_eq] at h; omega

/-- **Biggs's Non-Cyclicity Theorem.** For every `n ≥ 3`, `wheelCriticalGroup n` is not cyclic. -/
theorem not_isAddCyclic_wheelCriticalGroup {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsAddCyclic (wheelCriticalGroup n) := by
  rcases Nat.even_or_odd n with heven | hodd
  · rw [(wheelCriticalGroupEquivEven hn heven).isAddCyclic]
    have h4 : 4 ≤ n := by rcases heven with ⟨k, rfl⟩; omega
    have hf : 3 ≤ Nat.fib n := (by decide : 3 = Nat.fib 4).trans_le (Nat.fib_mono h4)
    exact not_isAddCyclic_zmod_prod_mul (by omega)
  · rw [(wheelCriticalGroupEquivOdd hn hodd).isAddCyclic]
    have hL : 4 ≤ Nat.lucas n := by
      by_cases h3 : n = 3
      · subst h3; rw [lucas_three_eq]
      · have hlt := Nat.lucas_strictMonoOn (by omega : 1 ≤ 3) (by omega : 1 ≤ n) (by omega)
        rw [lucas_three_eq] at hlt; omega
    exact not_isAddCyclic_zmod_prod_of_two_le_gcd (by rw [Nat.gcd_self]; omega)

end BiggsClassification

/-! ### Concrete witnesses and sharpness -/

section Witnesses

/-- Concrete classification for `W_3`: `wheelCriticalGroup 3 ≃+ ZMod 4 × ZMod 4`. -/
noncomputable def wheelCriticalGroupThreeEquiv : wheelCriticalGroup 3 ≃+ ZMod 4 × ZMod 4 :=
  lucas_three_eq ▸ wheelCriticalGroupEquivOdd (n := 3) (by omega) (by decide)

/-- `W_3` has critical group of order `16`. -/
theorem natCard_wheelCriticalGroup_three : Nat.card (wheelCriticalGroup 3) = 16 := by
  rw [natCard_wheelCriticalGroup (by omega), show 2 * 3 = 6 from rfl, lucas_six_eq]

/-- The reduced Laplacian of `W_3` has determinant `16`. -/
theorem wheelReducedLaplacian_det_three : (wheelReducedLaplacian 3).det = 16 := by
  rw [wheelReducedLaplacian_det (by omega), show 2 * 3 = 6 from rfl, lucas_six_eq]; norm_num

/-- `W_3` has a non-cyclic critical group. -/
theorem not_isAddCyclic_wheelCriticalGroup_three : ¬ IsAddCyclic (wheelCriticalGroup 3) :=
  not_isAddCyclic_wheelCriticalGroup (by omega)

/-- Concrete classification for `W_4`: `wheelCriticalGroup 4 ≃+ ZMod 3 × ZMod 15`. -/
noncomputable def wheelCriticalGroupFourEquiv : wheelCriticalGroup 4 ≃+ ZMod 3 × ZMod 15 :=
  wheelCriticalGroupEquivEven (n := 4) (by omega) (by decide)

/-- `W_4` has critical group of order `45`. -/
theorem natCard_wheelCriticalGroup_four : Nat.card (wheelCriticalGroup 4) = 45 := by
  rw [natCard_wheelCriticalGroup (by omega), show 2 * 4 = 8 from rfl, lucas_eight_eq]

/-- The reduced Laplacian of `W_4` has determinant `45`. -/
theorem wheelReducedLaplacian_det_four : (wheelReducedLaplacian 4).det = 45 := by
  rw [wheelReducedLaplacian_det (by omega), show 2 * 4 = 8 from rfl, lucas_eight_eq]; norm_num

/-- `W_4` has a non-cyclic critical group. -/
theorem not_isAddCyclic_wheelCriticalGroup_four : ¬ IsAddCyclic (wheelCriticalGroup 4) :=
  not_isAddCyclic_wheelCriticalGroup (by omega)

/-- Concrete classification for `W_6`: `wheelCriticalGroup 6 ≃+ ZMod 8 × ZMod 40`. -/
noncomputable def wheelCriticalGroupSixEquiv : wheelCriticalGroup 6 ≃+ ZMod 8 × ZMod 40 :=
  wheelCriticalGroupEquivEven (n := 6) (by omega) (by decide)

/-- `W_6` has critical group of order `320`. -/
theorem natCard_wheelCriticalGroup_six : Nat.card (wheelCriticalGroup 6) = 320 := by
  rw [natCard_wheelCriticalGroup (by omega), show 2 * 6 = 12 from rfl, lucas_twelve_eq]

/-- The reduced Laplacian of `W_6` has determinant `320`. -/
theorem wheelReducedLaplacian_det_six : (wheelReducedLaplacian 6).det = 320 := by
  rw [wheelReducedLaplacian_det (by omega), show 2 * 6 = 12 from rfl, lucas_twelve_eq]; norm_num

/-- `W_6` has a non-cyclic critical group. -/
theorem not_isAddCyclic_wheelCriticalGroup_six : ¬ IsAddCyclic (wheelCriticalGroup 6) :=
  not_isAddCyclic_wheelCriticalGroup (by omega)

/-- Sharpness witness: `wheelGraph 2` (`K_3`) has critical group of order `3`. -/
theorem natCard_wheelCriticalGroup_two : Nat.card (wheelCriticalGroup 2) = 3 := by
  rw [natCard_wheelCriticalGroup_eq_det]
  have hdeg : ∀ i : Fin 2, (wheelGraph 2).degree (some i) = 2 := fun i ↦ by
    rw [SimpleGraph.degree, wheelGraph_neighborFinset_some, Finset.card_insert_of_notMem (by simp),
      Finset.card_map, cycleGraph_neighborFinset]; fin_cases i <;> decide
  have hdiag : ∀ i : Fin 2, wheelReducedLaplacian 2 i i = 2 := fun i ↦ by
    rw [wheelReducedLaplacian_def, Matrix.submatrix_apply, lapMatrix, Matrix.sub_apply,
      degMatrix, Matrix.diagonal_apply_eq, adjMatrix_apply]; simp [hdeg i]
  rw [show (wheelReducedLaplacian 2).det = 3 by
    rw [Matrix.det_fin_two, hdiag 0, hdiag 1, wheelReducedLaplacian_apply_of_adj (by decide),
      wheelReducedLaplacian_apply_of_adj (by decide)]; norm_num]; rfl

/-- Sharpness witness for `3 ≤ n` in Biggs's theorem: `wheelCriticalGroup 2` has prime order `3`
and is therefore cyclic. -/
theorem isAddCyclic_wheelCriticalGroup_two : IsAddCyclic (wheelCriticalGroup 2) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact isAddCyclic_of_prime_card natCard_wheelCriticalGroup_two
end Witnesses

end SimpleGraph
