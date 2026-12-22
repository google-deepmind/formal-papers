module

public import PaperLib.Algebra.Lie.BigradedCohomology.TrivialWedge
public import PaperLib.Algebra.Lie.CentralExtension.Extension
public import PaperLib.Algebra.Lie.SchurMultiplier.Heisenberg
public import PaperLib.LinearAlgebra.Alternating.Wedge
public import TauCeti.Algebra.Lie.Cohomology.LowDegree

import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg
import TauCeti.LinearAlgebra.Alternating.Curry

/-!
# Chevalley–Eilenberg Cochain Splitting of Symplectic Heisenberg Lie Algebras

This module develops the universal exterior-form cochain splitting, cohomology decomposition, and
low-degree `q = 1, 2` cohomology bridges of the `(2m + 1)`-dimensional symplectic Heisenberg Lie
algebra `LieAlgebra.SymplecticHeisenbergLie K m` over an arbitrary commutative ring `K`.

## Main declarations

* `LieAlgebra.SymplecticHeisenbergLie.AltForm`,
  `LieAlgebra.SymplecticHeisenbergLie.vecIncl`,
  `LieAlgebra.SymplecticHeisenbergLie.vecProj`,
  `LieAlgebra.SymplecticHeisenbergLie.centralGen`,
  `LieAlgebra.SymplecticHeisenbergLie.centralDual`,
  `LieAlgebra.SymplecticHeisenbergLie.sympAlt`,
  `LieAlgebra.SymplecticHeisenbergLie.wedgeSymp`,
  `LieAlgebra.SymplecticHeisenbergLie.wedgeSympPow`: alternating `k`-forms on `Fin (2 * m) → K`,
  the symplectic `2`-form, and exterior multiplication by the symplectic `2`-form and its powers.
* `LieAlgebra.SymplecticHeisenbergLie.ceDiffCocycle`,
  `LieAlgebra.SymplecticHeisenbergLie.ceCoboundary`,
  `LieAlgebra.SymplecticHeisenbergLie.ceCohomology`,
  `LieAlgebra.SymplecticHeisenbergLie.ceCohomologyMk`,
  `LieAlgebra.SymplecticHeisenbergLie.ceCohomologyZeroEquiv`: scalar trivial-coefficient
  Chevalley–Eilenberg cohomology of `SymplecticHeisenbergLie K m`.
* `LieAlgebra.SymplecticHeisenbergLie.cochainSplitEquiv`,
  `LieAlgebra.SymplecticHeisenbergLie.cochainSplitEquiv_ceDiff`,
  `LieAlgebra.SymplecticHeisenbergLie.ceCohomologyOneEquiv`,
  `LieAlgebra.SymplecticHeisenbergLie.ceCohomologySuccSuccEquiv`: exterior-form splitting of the
  Chevalley–Eilenberg cochain complex and universal cohomology decomposition over any commutative
  ring.
* `LieAlgebra.SymplecticHeisenbergLie.ceOneCocycleEquiv`,
  `LieAlgebra.SymplecticHeisenbergLie.ceCohomologyOneEquivFirstCohomology`,
  `LieAlgebra.SymplecticHeisenbergLie.ceTwoCocycleEquiv`,
  `LieAlgebra.SymplecticHeisenbergLie.ceCohomologyTwoEquivSecondCohomology`: canonical bridges
  identifying `ceCohomology K m 1` with `TauCeti.LieModule.Cohomology.firstCohomology` and
  `ceCohomology K m 2` with `LieModule.Cohomology.secondCohomology`.

## References

* Tyler J. Evans, Alice Fialowski, Yong Yang, *On the cohomology of restricted Heisenberg Lie
  algebras*, arXiv:2402.14249 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u

open LieAlgebra.TrivialCohomology

namespace LieAlgebra.SymplecticHeisenbergLie

/-! ### Part 1: Alternating Forms, Symplectic Wedge, and Chevalley–Eilenberg Cohomology -/

section BasicDefs

variable (K : Type u) [CommRing K]

/-- Scalar alternating `k`-forms on the `n`-dimensional coordinate space `Fin n → K`. -/
abbrev AltForm (n k : ℕ) : Type u := (Fin n → K) [⋀^Fin k]→ₗ[K] K

/-- Canonical inclusion of the symplectic coordinate space `Fin (2 * m) → K` into
`SymplecticHeisenbergLie K m`. -/
def vecIncl (m : ℕ) : (Fin (2 * m) → K) →ₗ[K] SymplecticHeisenbergLie K m where
  toFun v := ⟨v, 0⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp]
theorem vecIncl_apply (m : ℕ) (v : Fin (2 * m) → K) : vecIncl K m v = ⟨v, 0⟩ := by rfl

/-- Canonical projection `SymplecticHeisenbergLie K m →ₗ[K] (Fin (2 * m) → K)`. -/
def vecProj (m : ℕ) : SymplecticHeisenbergLie K m →ₗ[K] (Fin (2 * m) → K) where
  toFun x := x.vec
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem vecProj_apply (m : ℕ) (x : SymplecticHeisenbergLie K m) : vecProj K m x = x.vec := by rfl

/-- The central basis element `z = (0, 1)` of `SymplecticHeisenbergLie K m`. -/
def centralGen (m : ℕ) : SymplecticHeisenbergLie K m := ⟨0, 1⟩

@[simp]
theorem centralGen_vec (m : ℕ) : (centralGen K m).vec = 0 := by rfl

@[simp]
theorem centralGen_centerCoord (m : ℕ) : (centralGen K m).centerCoord = 1 := by rfl

/-- The dual central coordinate `1`-cochain `z* : x ↦ x.centerCoord`. -/
def centralDual (m : ℕ) : Cochain K (SymplecticHeisenbergLie K m) 1 where
  toFun v := (v 0).centerCoord
  map_update_add' v i x y := by fin_cases i; simp
  map_update_smul' v i c x := by fin_cases i; simp
  map_eq_zero_of_eq' v i j _ hij := by fin_cases i; fin_cases j; exact absurd rfl hij

@[simp]
theorem centralDual_apply (m : ℕ) (v : Fin 1 → SymplecticHeisenbergLie K m) :
    centralDual K m v = (v 0).centerCoord := by rfl

/-- The standard symplectic `2`-form `ω` on `Fin (2 * m) → K`, given by
`ω(u, v) = ∑ i : Fin m, (u (2i) * v (2i + 1) - u (2i + 1) * v (2i))`. -/
def sympAlt (m : ℕ) : AltForm K (2 * m) 2 where
  toFun v := sympForm (v 0) (v 1)
  map_update_add' v i x y := by
    fin_cases i
    · change sympForm (Function.update v 0 (x + y) 0) (Function.update v 0 (x + y) 1) =
        sympForm (Function.update v 0 x 0) (Function.update v 0 x 1) +
          sympForm (Function.update v 0 y 0) (Function.update v 0 y 1)
      simp only [Function.update_self, Function.update_of_ne (by omega : (1 : Fin 2) ≠ 0)]
      exact sympForm_add_left x y (v 1)
    · change sympForm (Function.update v 1 (x + y) 0) (Function.update v 1 (x + y) 1) =
        sympForm (Function.update v 1 x 0) (Function.update v 1 x 1) +
          sympForm (Function.update v 1 y 0) (Function.update v 1 y 1)
      simp only [Function.update_self, Function.update_of_ne (by omega : (0 : Fin 2) ≠ 1)]
      exact sympForm_add_right (v 0) x y
  map_update_smul' v i c x := by
    fin_cases i
    · change sympForm (Function.update v 0 (c • x) 0) (Function.update v 0 (c • x) 1) =
        c • sympForm (Function.update v 0 x 0) (Function.update v 0 x 1)
      simp only [Function.update_self, Function.update_of_ne (by omega : (1 : Fin 2) ≠ 0),
        smul_eq_mul]
      exact sympForm_smul_left c x (v 1)
    · change sympForm (Function.update v 1 (c • x) 0) (Function.update v 1 (c • x) 1) =
        c • sympForm (Function.update v 1 x 0) (Function.update v 1 x 1)
      simp only [Function.update_self, Function.update_of_ne (by omega : (0 : Fin 2) ≠ 1),
        smul_eq_mul]
      exact sympForm_smul_right c (v 0) x
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hv ▸ sympForm_self (v 0)
    · exact hv.symm ▸ sympForm_self (v 1)
    · exact absurd rfl hij

@[simp]
theorem sympAlt_apply (m : ℕ) (v : Fin 2 → Fin (2 * m) → K) :
    sympAlt K m v = sympForm (v 0) (v 1) := by rfl

/-- Exterior multiplication by the symplectic `2`-form `sympAlt K m`, raising degree by `2`. -/
noncomputable def wedgeSymp (m k : ℕ) : AltForm K (2 * m) k →ₗ[K] AltForm K (2 * m) (k + 2) where
  toFun β :=
    (AlternatingMap.pairedWedge (LinearMap.mul K K) (sympAlt K m) β).domDomCongr
      (finCongr (Nat.add_comm 2 k))
  map_add' β₁ β₂ := by
    ext v
    simp [AlternatingMap.pairedWedge_add_right]
  map_smul' c β := by
    ext v
    simp [AlternatingMap.pairedWedge_smul_right]

/-- Definitional formula for `wedgeSymp`. -/
theorem wedgeSymp_def (m k : ℕ) (β : AltForm K (2 * m) k) :
    wedgeSymp K m k β =
      (AlternatingMap.pairedWedge (LinearMap.mul K K) (sympAlt K m) β).domDomCongr
        (finCongr (Nat.add_comm 2 k)) := by rfl

/-- The `t`-fold iterate of `wedgeSymp K m`, mapping `AltForm K (2 * m) k` into
`AltForm K (2 * m) (k + 2 * t)`. -/
noncomputable def wedgeSympPow (m : ℕ) :
    (t k : ℕ) → AltForm K (2 * m) k →ₗ[K] AltForm K (2 * m) (k + 2 * t)
  | 0, _ => LinearMap.id
  | t + 1, k => (wedgeSymp K m (k + 2 * t)).comp (wedgeSympPow m t k)

theorem wedgeSympPow_zero (m k : ℕ) (β : AltForm K (2 * m) k) :
    wedgeSympPow K m 0 k β = β := by rfl

@[simp]
theorem wedgeSympPow_succ (m t k : ℕ) (β : AltForm K (2 * m) k) :
    wedgeSympPow K m (t + 1) k β = wedgeSymp K m (k + 2 * t) (wedgeSympPow K m t k β) := by rfl

/-- The Chevalley–Eilenberg differential `ceDiff K (SymplecticHeisenbergLie K m) n` with codomain
restricted to the `(n + 1)`-cocycles `LinearMap.ker (ceDiff K _ (n + 1))`. -/
def ceDiffCocycle (m n : ℕ) :
    Cochain K (SymplecticHeisenbergLie K m) n →ₗ[K]
      LinearMap.ker (ceDiff K (SymplecticHeisenbergLie K m) (n + 1)) :=
  (ceDiff K (SymplecticHeisenbergLie K m) n).codRestrict
    (LinearMap.ker (ceDiff K (SymplecticHeisenbergLie K m) (n + 1)))
    (fun ω ↦ ceDiff_ceDiff n ω)

@[simp]
theorem coe_ceDiffCocycle (m n : ℕ) (ω : Cochain K (SymplecticHeisenbergLie K m) n) :
    (ceDiffCocycle K m n ω : Cochain K (SymplecticHeisenbergLie K m) (n + 1)) =
      ceDiff K (SymplecticHeisenbergLie K m) n ω := by rfl

/-- The `q`-coboundary submodule inside `LinearMap.ker (ceDiff K (SymplecticHeisenbergLie K m) q)`.
In degree `0` this is `⊥`, and in degree `n + 1` it is `LinearMap.range (ceDiffCocycle K m n)`. -/
def ceCoboundary (m : ℕ) :
    (q : ℕ) → Submodule K (LinearMap.ker (ceDiff K (SymplecticHeisenbergLie K m) q))
  | 0 => ⊥
  | n + 1 => LinearMap.range (ceDiffCocycle K m n)

@[simp]
theorem ceCoboundary_zero (m : ℕ) : ceCoboundary K m 0 = ⊥ := by rfl

@[simp]
theorem ceCoboundary_succ (m n : ℕ) :
    ceCoboundary K m (n + 1) = LinearMap.range (ceDiffCocycle K m n) := by rfl

/-- The degree-`q` Chevalley–Eilenberg cohomology of `SymplecticHeisenbergLie K m` with trivial
scalar coefficients `K`. -/
abbrev ceCohomology (m q : ℕ) : Type u :=
  LinearMap.ker (ceDiff K (SymplecticHeisenbergLie K m) q) ⧸ ceCoboundary K m q

/-- Canonical projection from `q`-cocycles to `ceCohomology K m q`. -/
def ceCohomologyMk (m q : ℕ) :
    LinearMap.ker (ceDiff K (SymplecticHeisenbergLie K m) q) →ₗ[K] ceCohomology K m q :=
  (ceCoboundary K m q).mkQ

theorem ceCohomologyMk_def (m q : ℕ) :
    ceCohomologyMk K m q = (ceCoboundary K m q).mkQ := by rfl

/-- Degree-`0` Chevalley–Eilenberg cohomology of `SymplecticHeisenbergLie K m` is canonically
isomorphic to `K`. -/
def ceCohomologyZeroEquiv (m : ℕ) : ceCohomology K m 0 ≃ₗ[K] K :=
  (Submodule.quotEquivOfEqBot (ceCoboundary K m 0) rfl).trans <|
    (LinearEquiv.ofTop (LinearMap.ker (ceDiff K (SymplecticHeisenbergLie K m) 0))
      (LinearMap.ker_eq_top.mpr (LinearMap.ext ceDiff_zero))).trans
      { toFun := fun ω ↦ ω ![]
        invFun := fun c ↦ AlternatingMap.constOfIsEmpty K _ (Fin 0) c
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun ω ↦ by
          ext v
          have hv : v = ![] := Subsingleton.elim _ _
          simp [hv]
        right_inv := fun _ ↦ rfl }

end BasicDefs

/-! ### Part 2: Exterior-Form Cochain Splitting and Differential Compatibility -/

section CochainSplitting

variable (K : Type u) [CommRing K] (m : ℕ)

private theorem vecDecomp (x : SymplecticHeisenbergLie K m) :
    x = vecIncl K m x.vec + x.centerCoord • centralGen K m := by
  ext <;> simp

private lemma centralDual_comp_vecIncl :
    (centralDual K m).compLinearMap (vecIncl K m) = 0 := by
  ext v; simp

private lemma curryLeft_centralDual_centralGen :
    (centralDual K m).curryLeft (centralGen K m) =
      AlternatingMap.constOfIsEmpty K (SymplecticHeisenbergLie K m) (Fin 0) (1 : K) := by
  ext v; rfl

private lemma curryLeft_pullback_centralGen {n : ℕ} (α : AltForm K (2 * m) (n + 1)) :
    (α.compLinearMap (vecProj K m)).curryLeft (centralGen K m) = 0 := by
  rw [AlternatingMap.curryLeft_compLinearMap]
  ext v
  simp

private lemma pullback_eq_zero_of_curryLeft_centralGen_and_vecIncl {n : ℕ}
    (ψ : Cochain K (SymplecticHeisenbergLie K m) (n + 1))
    (hcur : ψ.curryLeft (centralGen K m) = 0)
    (hres : ψ.compLinearMap (vecIncl K m) = 0) :
    ψ = 0 := by
  ext v
  have hv : v = fun i ↦ vecIncl K m (v i).vec + (v i).centerCoord • centralGen K m := by
    funext i; exact vecDecomp K m (v i)
  conv_lhs => rw [hv]
  rw [AlternatingMap.map_add_smul_of_curryLeft_eq_zero hcur]
  have := DFunLike.congr_fun hres (fun i ↦ (v i).vec)
  simpa using this

private noncomputable def zWedgePullback (n : ℕ) :
    AltForm K (2 * m) n →ₗ[K] Cochain K (SymplecticHeisenbergLie K m) (n + 1) where
  toFun β :=
    (AlternatingMap.pairedWedge (LinearMap.mul K K) (centralDual K m)
      (β.compLinearMap (vecProj K m))).domDomCongr (finCongr (Nat.add_comm 1 n))
  map_add' β₁ β₂ := by
    ext v
    have hcomp : (β₁ + β₂).compLinearMap (vecProj K m) =
        β₁.compLinearMap (vecProj K m) + β₂.compLinearMap (vecProj K m) := by ext w; rfl
    simp [hcomp, AlternatingMap.pairedWedge_add_right]
  map_smul' c β := by
    ext v
    have hcomp : (c • β).compLinearMap (vecProj K m) =
        c • (β.compLinearMap (vecProj K m)) := by ext w; rfl
    simp [hcomp, AlternatingMap.pairedWedge_smul_right]

private lemma zWedgePullback_comp_vecIncl {n : ℕ} (β : AltForm K (2 * m) n) :
    (zWedgePullback K m n β).compLinearMap (vecIncl K m) = 0 := by
  ext v
  have h1 := DFunLike.congr_fun
    (AlternatingMap.pairedWedge_compLinearMap (LinearMap.mul K K) (centralDual K m)
      (β.compLinearMap (vecProj K m)) (vecIncl K m))
    (v ∘ finCongr (Nat.add_comm 1 n))
  rw [centralDual_comp_vecIncl, AlternatingMap.pairedWedge_zero_left] at h1
  change AlternatingMap.pairedWedge (LinearMap.mul K K) (centralDual K m)
    (β.compLinearMap (vecProj K m)) (vecIncl K m ∘ (v ∘ finCongr (Nat.add_comm 1 n))) = 0
  exact h1

private lemma curryLeft_zWedgePullback_centralGen {n : ℕ} (β : AltForm K (2 * m) n) :
    (zWedgePullback K m n β).curryLeft (centralGen K m) = β.compLinearMap (vecProj K m) := by
  cases n with
  | zero =>
    ext v
    have h0 := AlternatingMap.curryLeft_pairedWedge_zero_right (LinearMap.mul K K)
      (centralDual K m) (β.compLinearMap (vecProj K m)) (centralGen K m)
    rw [curryLeft_centralDual_centralGen] at h0
    have h1 := DFunLike.congr_fun h0 v
    have hv0 : (0 : Fin 0 → SymplecticHeisenbergLie K m) = v := Subsingleton.elim _ _
    have hfin : (Matrix.vecCons (centralGen K m) v ∘ finCongr (Nat.add_comm 1 0)) =
        Matrix.vecCons (centralGen K m) v := by
      funext i; fin_cases i; rfl
    change AlternatingMap.pairedWedge (LinearMap.mul K K) (centralDual K m)
      (β.compLinearMap (vecProj K m))
      (Matrix.vecCons (centralGen K m) v ∘ finCongr (Nat.add_comm 1 0)) = _
    rw [hfin]
    change ((AlternatingMap.pairedWedge (LinearMap.mul K K) (centralDual K m)
      (β.compLinearMap (vecProj K m))).curryLeft (centralGen K m)) v = _
    rw [h1]
    simp [hv0]
  | succ n =>
    change ((AlternatingMap.pairedWedge (LinearMap.mul K K) (centralDual K m)
      (β.compLinearMap (vecProj K m))).domDomCongr
        (finCongr (Nat.add_comm 1 (n + 1)))).curryLeft (centralGen K m) = _
    rw [AlternatingMap.curryLeft_domDomCongr_finCongr,
      AlternatingMap.curryLeft_pairedWedge, curryLeft_centralDual_centralGen,
      curryLeft_pullback_centralGen, AlternatingMap.pairedWedge_zero_right, smul_zero, add_zero,
      AlternatingMap.domDomCongr_finCongr_trans]
    have h0 := AlternatingMap.pairedWedge_zero_deg_left (LinearMap.mul K K)
      (AlternatingMap.constOfIsEmpty K (SymplecticHeisenbergLie K m) (Fin 0) (1 : K))
      (β.compLinearMap (vecProj K m))
    rw [h0]
    ext v
    simp

/-- Splitting a `(n + 1)`-cochain on `SymplecticHeisenbergLie K m` into its restriction to
`Fin (2 * m) → K` and its interior contraction with the central basis element `z = (0, 1)`. -/
noncomputable def cochainSplitEquiv (n : ℕ) :
    Cochain K (SymplecticHeisenbergLie K m) (n + 1) ≃ₗ[K]
      AltForm K (2 * m) (n + 1) × AltForm K (2 * m) n where
  toFun φ :=
    (φ.compLinearMap (vecIncl K m),
     (φ.curryLeft (centralGen K m)).compLinearMap (vecIncl K m))
  invFun p := p.1.compLinearMap (vecProj K m) + zWedgePullback K m n p.2
  map_add' φ₁ φ₂ := by
    ext v <;> simp
  map_smul' c φ := by
    ext v <;> simp
  left_inv φ := by
    let ψ : Cochain K (SymplecticHeisenbergLie K m) (n + 1) :=
      φ - ((φ.compLinearMap (vecIncl K m)).compLinearMap (vecProj K m) +
        zWedgePullback K m n ((φ.curryLeft (centralGen K m)).compLinearMap (vecIncl K m)))
    suffices hψ : ψ = 0 from (sub_eq_zero.mp hψ).symm
    have hcur_res : (ψ.curryLeft (centralGen K m)).compLinearMap (vecIncl K m) = 0 := by
      have hcur_sub : ψ.curryLeft (centralGen K m) =
          φ.curryLeft (centralGen K m) -
            (((φ.compLinearMap (vecIncl K m)).compLinearMap (vecProj K m)).curryLeft
                (centralGen K m) +
              (zWedgePullback K m n
                ((φ.curryLeft (centralGen K m)).compLinearMap (vecIncl K m))).curryLeft
                (centralGen K m)) := by
        ext w
        simp only [ψ, AlternatingMap.curryLeft_apply_apply, sub_apply, add_apply,
          AlternatingMap.compLinearMap_apply]
      rw [hcur_sub, curryLeft_pullback_centralGen, zero_add, curryLeft_zWedgePullback_centralGen]
      ext v
      simp
    have hcur : ψ.curryLeft (centralGen K m) = 0 := by
      cases n with
      | zero =>
        ext v
        have h := DFunLike.congr_fun hcur_res ![]
        have hv : Matrix.vecCons (centralGen K m) v =
            Matrix.vecCons (centralGen K m) (fun i ↦ vecIncl K m (![] i)) := by
          funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ j => exact j.elim0
        change ψ (Matrix.vecCons (centralGen K m) v) = 0
        rw [hv]
        exact h
      | succ n =>
        exact pullback_eq_zero_of_curryLeft_centralGen_and_vecIncl K m
          (ψ.curryLeft (centralGen K m)) (ψ.curryLeft_same (centralGen K m)) hcur_res
    have hres : ψ.compLinearMap (vecIncl K m) = 0 := by
      ext v
      have hz := DFunLike.congr_fun
        (zWedgePullback_comp_vecIncl K m
          ((φ.curryLeft (centralGen K m)).compLinearMap (vecIncl K m))) v
      simp only [AlternatingMap.compLinearMap_apply, zero_apply] at hz
      change φ (fun i ↦ vecIncl K m (v i)) -
        (φ (fun i ↦ vecIncl K m (vecProj K m (vecIncl K m (v i)))) +
          zWedgePullback K m n ((φ.curryLeft (centralGen K m)).compLinearMap (vecIncl K m))
            (fun i ↦ vecIncl K m (v i))) = 0
      rw [hz, add_zero]
      have hcomp : (fun i ↦ vecIncl K m (vecProj K m (vecIncl K m (v i)))) =
          (fun i ↦ vecIncl K m (v i)) := by
        funext i; rfl
      rw [hcomp, sub_self]
    exact pullback_eq_zero_of_curryLeft_centralGen_and_vecIncl K m ψ hcur hres
  right_inv p := by
    rcases p with ⟨α, β⟩
    ext v
    · have hz := DFunLike.congr_fun (zWedgePullback_comp_vecIncl K m β) v
      simp only [AlternatingMap.compLinearMap_apply, zero_apply] at hz
      change α (fun i ↦ vecProj K m (vecIncl K m (v i))) +
        zWedgePullback K m n β (fun i ↦ vecIncl K m (v i)) = α v
      rw [hz, add_zero]
      rfl
    · have hcur :
          (α.compLinearMap (vecProj K m) + zWedgePullback K m n β).curryLeft (centralGen K m) =
            β.compLinearMap (vecProj K m) := by
        rw [AlternatingMap.curryLeft_add, LinearMap.add_apply, curryLeft_pullback_centralGen,
          zero_add, curryLeft_zWedgePullback_centralGen]
      have h := DFunLike.congr_fun hcur (fun i ↦ vecIncl K m (v i))
      exact h

@[simp]
theorem cochainSplitEquiv_fst (n : ℕ) (φ : Cochain K (SymplecticHeisenbergLie K m) (n + 1)) :
    (cochainSplitEquiv K m n φ).1 = φ.compLinearMap (vecIncl K m) := by rfl

@[simp]
theorem cochainSplitEquiv_snd (n : ℕ) (φ : Cochain K (SymplecticHeisenbergLie K m) (n + 1)) :
    (cochainSplitEquiv K m n φ).2 =
      (φ.curryLeft (centralGen K m)).compLinearMap (vecIncl K m) := by rfl

private lemma lie_cochainTrivEquiv_pullback {n : ℕ} (x : SymplecticHeisenbergLie K m)
    (α : AltForm K (2 * m) n) :
    ⁅x, cochainTrivEquiv K (SymplecticHeisenbergLie K m) n (α.compLinearMap (vecProj K m))⁆ =
      0 := by
  ext v
  rw [AlternatingMap.lie_apply, trivial_lie_zero, zero_sub]
  simp only [zero_apply, neg_eq_zero]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hval : TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K
      (cochainTrivEquiv K (SymplecticHeisenbergLie K m) n (α.compLinearMap (vecProj K m))
        (Function.update v i ⁅x, v i⁆)) = 0 := by
    rw [cochainTrivEquiv_apply, AlternatingMap.compLinearMap_apply]
    have h0 : (vecProj K m ∘ Function.update v i ⁅x, v i⁆) i = 0 := by simp
    exact α.map_coord_zero i h0
  exact (TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K).injective (by simpa using hval)

private lemma ceDiff_pullback_eq_zero :
    ∀ (n : ℕ) (α : AltForm K (2 * m) n),
      ceDiff K (SymplecticHeisenbergLie K m) n (α.compLinearMap (vecProj K m)) = 0
  | 0, α => ceDiff_zero _
  | n + 1, α => by
    apply (cochainTrivEquiv K (SymplecticHeisenbergLie K m) (n + 2)).injective
    rw [map_zero]
    apply AlternatingMap.curryLeft_injective
    ext x v
    have htriv : cochainTrivEquiv K (SymplecticHeisenbergLie K m) (n + 2)
        (ceDiff K (SymplecticHeisenbergLie K m) (n + 1) (α.compLinearMap (vecProj K m))) =
        TauCeti.LieModule.Cohomology.d K (SymplecticHeisenbergLie K m)
          (TrivialLieModule K (SymplecticHeisenbergLie K m) K) (n + 1)
          (cochainTrivEquiv K (SymplecticHeisenbergLie K m) (n + 1)
            (α.compLinearMap (vecProj K m))) := by
      simp [ceDiff_def]
    rw [htriv, TauCeti.LieModule.Cohomology.curryLeft_d_succ, lie_cochainTrivEquiv_pullback,
      zero_sub]
    have hcur : (cochainTrivEquiv K (SymplecticHeisenbergLie K m) (n + 1)
        (α.compLinearMap (vecProj K m))).curryLeft x =
        cochainTrivEquiv K (SymplecticHeisenbergLie K m) n
          ((α.curryLeft x.vec).compLinearMap (vecProj K m)) := by
      ext w
      apply (TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K).injective
      have hvc : (fun i ↦ (Matrix.vecCons x w i).vec) =
          Matrix.vecCons x.vec (fun i ↦ (w i).vec) := by
        ext i; cases i using Fin.cases <;> rfl
      simp [hvc]
    rw [hcur]
    have hih := congrArg (cochainTrivEquiv K (SymplecticHeisenbergLie K m) (n + 1))
      (ceDiff_pullback_eq_zero n (α.curryLeft x.vec))
    simp only [ceDiff_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, map_zero] at hih
    simp [hih]

private def mulTriv :
    TrivialLieModule K (SymplecticHeisenbergLie K m) K →ₗ[K]
      TrivialLieModule K (SymplecticHeisenbergLie K m) K →ₗ[K]
        TrivialLieModule K (SymplecticHeisenbergLie K m) K :=
  LinearMap.mk₂ K
    (fun a b ↦
      (TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K).symm
        (TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K a *
          TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K b))
    (fun a₁ a₂ b ↦ by simp [add_mul])
    (fun c a b ↦ by
      apply (TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K).injective
      simp [mul_assoc])
    (fun a b₁ b₂ ↦ by simp [mul_add])
    (fun c a b ↦ by
      apply (TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K).injective
      simp [mul_left_comm])

private lemma cochainTrivEquiv_eq_comp {n : ℕ}
    (φ : Cochain K (SymplecticHeisenbergLie K m) n) :
    cochainTrivEquiv K (SymplecticHeisenbergLie K m) n φ =
      (TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K).symm.toLinearMap.compAlternatingMap
        φ := by
  ext v
  apply (TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K).injective
  simp

private lemma cochainTrivEquiv_pairedWedge {k l : ℕ}
    (φ : Cochain K (SymplecticHeisenbergLie K m) k)
    (ψ : Cochain K (SymplecticHeisenbergLie K m) l) :
    cochainTrivEquiv K (SymplecticHeisenbergLie K m) (k + l)
        (AlternatingMap.pairedWedge (LinearMap.mul K K) φ ψ) =
      AlternatingMap.pairedWedge (mulTriv K m)
        (cochainTrivEquiv K (SymplecticHeisenbergLie K m) k φ)
        (cochainTrivEquiv K (SymplecticHeisenbergLie K m) l ψ) := by
  rw [cochainTrivEquiv_eq_comp, cochainTrivEquiv_eq_comp, cochainTrivEquiv_eq_comp]
  exact AlternatingMap.compAlternatingMap_pairedWedge (LinearMap.mul K K) (mulTriv K m)
    (TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K).symm.toLinearMap
    (TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K).symm.toLinearMap
    (TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K).symm.toLinearMap
    (fun a b ↦ by simp [mulTriv]) φ ψ

private lemma lie_cochainTrivEquiv_centralDual (x : SymplecticHeisenbergLie K m) :
    ⁅x, cochainTrivEquiv K (SymplecticHeisenbergLie K m) 1 (centralDual K m)⁆ =
      cochainTrivEquiv K (SymplecticHeisenbergLie K m) 1
        (-((sympAlt K m).curryLeft x.vec).compLinearMap (vecProj K m)) := by
  ext v
  apply (TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K).injective
  rw [AlternatingMap.lie_apply, trivial_lie_zero, zero_sub, map_neg, Fin.sum_univ_one,
    cochainTrivEquiv_apply, cochainTrivEquiv_apply]
  simp

private lemma ceDiff_zWedgePullback :
    ∀ (n : ℕ) (β : AltForm K (2 * m) n),
      ceDiff K (SymplecticHeisenbergLie K m) (n + 1) (zWedgePullback K m n β) =
        (-(wedgeSymp K m n β)).compLinearMap (vecProj K m)
  | 0, β => by
    ext v
    have hv : v = ![v 0, v 1] := by
      funext i; fin_cases i <;> rfl
    rw [hv, ceDiff_one_apply]
    have h0 : zWedgePullback K m 0 β ![⁅v 0, v 1⁆] =
        sympForm (v 0).vec (v 1).vec * β ![] := by
      have h := AlternatingMap.pairedWedge_zero_deg_right_apply (LinearMap.mul K K)
        (centralDual K m) (β.compLinearMap (vecProj K m))
        (![⁅v 0, v 1⁆] ∘ finCongr (Nat.add_comm 1 0))
      have hnil :
          (fun i : Fin 0 ↦ (vecProj K m) ((0 : Fin 0 → SymplecticHeisenbergLie K m) i)) = ![] :=
        Subsingleton.elim _ _
      change AlternatingMap.pairedWedge (LinearMap.mul K K) (centralDual K m)
        (β.compLinearMap (vecProj K m)) (![⁅v 0, v 1⁆] ∘ finCongr (Nat.add_comm 1 0)) = _
      rw [h]
      simp only [LinearMap.mul_apply', centralDual_apply, Function.comp_apply,
        finCongr_apply, Fin.cast_zero, Matrix.cons_val_zero, centerCoord_bracket,
        AlternatingMap.compLinearMap_apply, hnil]
    have h1 : wedgeSymp K m 0 β (fun i ↦ vecProj K m (![v 0, v 1] i)) =
        sympForm (v 0).vec (v 1).vec * β ![] := by
      have h := AlternatingMap.pairedWedge_zero_deg_right_apply (LinearMap.mul K K)
        (sympAlt K m) β ((fun i ↦ vecProj K m (![v 0, v 1] i)) ∘ finCongr (Nat.add_comm 2 0))
      have hnil : (0 : Fin 0 → Fin (2 * m) → K) = ![] := Subsingleton.elim _ _
      change AlternatingMap.pairedWedge (LinearMap.mul K K) (sympAlt K m) β
        ((fun i ↦ vecProj K m (![v 0, v 1] i)) ∘ finCongr (Nat.add_comm 2 0)) = _
      rw [h]
      have hcast1 : Fin.cast (Nat.add_comm 2 0) (1 : Fin 2) = (1 : Fin 2) := rfl
      simp only [LinearMap.mul_apply', sympAlt_apply, Function.comp_apply,
        finCongr_apply, Fin.cast_zero, hcast1, Matrix.cons_val_zero, Matrix.cons_val_one,
        vecProj_apply, hnil]
    rw [h0]
    change -(sympForm (v 0).vec (v 1).vec * β ![]) =
      -wedgeSymp K m 0 β (fun i ↦ vecProj K m (![v 0, v 1] i))
    rw [h1]
  | n + 1, β => by
    apply (cochainTrivEquiv K (SymplecticHeisenbergLie K m) (n + 3)).injective
    apply AlternatingMap.curryLeft_injective
    ext x w
    have htriv : cochainTrivEquiv K (SymplecticHeisenbergLie K m) (n + 3)
        (ceDiff K (SymplecticHeisenbergLie K m) (n + 2) (zWedgePullback K m (n + 1) β)) =
        TauCeti.LieModule.Cohomology.d K (SymplecticHeisenbergLie K m)
          (TrivialLieModule K (SymplecticHeisenbergLie K m) K) (n + 2)
          (cochainTrivEquiv K (SymplecticHeisenbergLie K m) (n + 2)
            (zWedgePullback K m (n + 1) β)) := by
      simp [ceDiff_def]
    rw [htriv, TauCeti.LieModule.Cohomology.curryLeft_d_succ]
    have hzw : cochainTrivEquiv K (SymplecticHeisenbergLie K m) (n + 2)
        (zWedgePullback K m (n + 1) β) =
        (AlternatingMap.pairedWedge (mulTriv K m)
          (cochainTrivEquiv K (SymplecticHeisenbergLie K m) 1 (centralDual K m))
          (cochainTrivEquiv K (SymplecticHeisenbergLie K m) (n + 1)
            (β.compLinearMap (vecProj K m)))).domDomCongr (finCongr (Nat.add_comm 1 (n + 1))) := by
      rw [← cochainTrivEquiv_pairedWedge]
      ext u
      apply (TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K).injective
      simp [zWedgePullback]
    have hlie :
        ⁅x, cochainTrivEquiv K (SymplecticHeisenbergLie K m) (n + 2)
          (zWedgePullback K m (n + 1) β)⁆ =
        cochainTrivEquiv K (SymplecticHeisenbergLie K m) (n + 2)
          (((AlternatingMap.pairedWedge (LinearMap.mul K K)
            (-((sympAlt K m).curryLeft x.vec)) β).domDomCongr
              (finCongr (Nat.add_comm 1 (n + 1)))).compLinearMap (vecProj K m)) := by
      have hlie0 :
          ⁅x, AlternatingMap.pairedWedge (mulTriv K m)
            (cochainTrivEquiv K (SymplecticHeisenbergLie K m) 1 (centralDual K m))
            (cochainTrivEquiv K (SymplecticHeisenbergLie K m) (n + 1)
              (β.compLinearMap (vecProj K m)))⁆ =
          AlternatingMap.pairedWedge (mulTriv K m)
            (cochainTrivEquiv K (SymplecticHeisenbergLie K m) 1
              (-((sympAlt K m).curryLeft x.vec).compLinearMap (vecProj K m)))
            (cochainTrivEquiv K (SymplecticHeisenbergLie K m) (n + 1)
              (β.compLinearMap (vecProj K m))) := by
        rw [AlternatingMap.lie_pairedWedge x (fun a b ↦ by simp [trivial_lie_zero]),
          lie_cochainTrivEquiv_centralDual, lie_cochainTrivEquiv_pullback,
          AlternatingMap.pairedWedge_zero_right, add_zero]
      ext u
      rw [hzw]
      have hdom : ∀ (f : SymplecticHeisenbergLie K m [⋀^Fin (1 + (n + 1))]→ₗ[K]
            TrivialLieModule K (SymplecticHeisenbergLie K m) K),
          ⁅x, f.domDomCongr (finCongr (Nat.add_comm 1 (n + 1)))⁆ u =
            ⁅x, f⁆ (u ∘ finCongr (Nat.add_comm 1 (n + 1))) := by
        intro f
        simp only [AlternatingMap.lie_apply, AlternatingMap.domDomCongr_apply]
        congr 1
        refine Fintype.sum_equiv (finCongr (Nat.add_comm 1 (n + 1))).symm _ _ fun i ↦ ?_
        congr 1
        funext j
        by_cases hj : finCongr (Nat.add_comm 1 (n + 1)) j = i
        · subst hj
          simp
        · have hne : j ≠ (finCongr (Nat.add_comm 1 (n + 1))).symm i := by
            intro heq; apply hj; rw [heq]; simp
          simp only [Function.comp_apply, Function.update_of_ne hj, Function.update_of_ne hne]
      rw [hdom, hlie0, ← cochainTrivEquiv_pairedWedge]
      apply (TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K).injective
      have hcomp := DFunLike.congr_fun
        (AlternatingMap.pairedWedge_compLinearMap (LinearMap.mul K K)
          ((sympAlt K m).curryLeft x.vec) β (vecProj K m))
        (u ∘ finCongr (Nat.add_comm 1 (n + 1)))
      simp only [cochainTrivEquiv_apply, AlternatingMap.compLinearMap_apply,
        AlternatingMap.domDomCongr_apply, AlternatingMap.pairedWedge_neg_left, neg_apply]
      congr 1
      exact hcomp.symm
    have hcur_zw :
        (cochainTrivEquiv K (SymplecticHeisenbergLie K m) (n + 2)
          (zWedgePullback K m (n + 1) β)).curryLeft x =
        cochainTrivEquiv K (SymplecticHeisenbergLie K m) (n + 1)
          ((x.centerCoord • β).compLinearMap (vecProj K m) -
            zWedgePullback K m n (β.curryLeft x.vec)) := by
      have hc : (zWedgePullback K m (n + 1) β).curryLeft x =
          (x.centerCoord • β).compLinearMap (vecProj K m) -
            zWedgePullback K m n (β.curryLeft x.vec) := by
        change ((AlternatingMap.pairedWedge (LinearMap.mul K K) (centralDual K m)
          (β.compLinearMap (vecProj K m))).domDomCongr
            (finCongr (Nat.add_comm 1 (n + 1)))).curryLeft x = _
        rw [AlternatingMap.curryLeft_domDomCongr_finCongr, AlternatingMap.curryLeft_pairedWedge,
          AlternatingMap.domDomCongr_add, AlternatingMap.domDomCongr_finCongr_trans]
        have h1 :
            (AlternatingMap.pairedWedge (LinearMap.mul K K) ((centralDual K m).curryLeft x)
              (β.compLinearMap (vecProj K m))).domDomCongr
                (finCongr (Nat.zero_add (n + 1))) =
              (x.centerCoord • β).compLinearMap (vecProj K m) := by
          rw [AlternatingMap.pairedWedge_zero_deg_left]
          ext u
          simp
        have h2 :
            ((-1 : ℤ) ^ (0 + 1) •
              AlternatingMap.pairedWedge (LinearMap.mul K K) (centralDual K m)
                ((β.compLinearMap (vecProj K m)).curryLeft x)).domDomCongr
                  (finCongr (Nat.add_comm 1 n)) =
              -(zWedgePullback K m n (β.curryLeft x.vec)) := by
          ext u
          simp [zWedgePullback, AlternatingMap.curryLeft_compLinearMap]
        rw [h1, h2, sub_eq_add_neg]
      ext u
      apply (TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K).injective
      simpa [AlternatingMap.curryLeft_apply_apply] using DFunLike.congr_fun hc u
    rw [hlie, hcur_zw]
    have hd_cur :
        TauCeti.LieModule.Cohomology.d K (SymplecticHeisenbergLie K m)
          (TrivialLieModule K (SymplecticHeisenbergLie K m) K) (n + 1)
          (cochainTrivEquiv K (SymplecticHeisenbergLie K m) (n + 1)
            ((x.centerCoord • β).compLinearMap (vecProj K m) -
              zWedgePullback K m n (β.curryLeft x.vec))) =
        cochainTrivEquiv K (SymplecticHeisenbergLie K m) (n + 2)
          ((wedgeSymp K m n (β.curryLeft x.vec)).compLinearMap (vecProj K m)) := by
      have h0 :
          ceDiff K (SymplecticHeisenbergLie K m) (n + 1)
            ((x.centerCoord • β).compLinearMap (vecProj K m) -
              zWedgePullback K m n (β.curryLeft x.vec)) =
          (wedgeSymp K m n (β.curryLeft x.vec)).compLinearMap (vecProj K m) := by
        rw [map_sub, ceDiff_pullback_eq_zero, ceDiff_zWedgePullback, zero_sub]
        ext u; simp
      have h1 := congrArg (cochainTrivEquiv K (SymplecticHeisenbergLie K m) (n + 2)) h0
      simpa [ceDiff_def] using h1
    rw [hd_cur]
    apply (TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K).injective
    simp only [sub_apply, map_sub, cochainTrivEquiv_apply,
      AlternatingMap.curryLeft_apply_apply, AlternatingMap.compLinearMap_apply,
      neg_apply, AlternatingMap.domDomCongr_apply, AlternatingMap.pairedWedge_neg_left]
    have hcur_w :
        (wedgeSymp K m (n + 1) β).curryLeft x.vec =
          (AlternatingMap.pairedWedge (LinearMap.mul K K)
            ((sympAlt K m).curryLeft x.vec) β).domDomCongr (finCongr (Nat.add_comm 1 (n + 1))) +
          wedgeSymp K m n (β.curryLeft x.vec) := by
      rw [wedgeSymp_def, AlternatingMap.curryLeft_domDomCongr_finCongr,
        AlternatingMap.curryLeft_pairedWedge, AlternatingMap.domDomCongr_add,
        AlternatingMap.domDomCongr_finCongr_trans]
      simp [wedgeSymp_def]
    have hval := DFunLike.congr_fun hcur_w (fun i ↦ vecProj K m (w i))
    simp only [AlternatingMap.curryLeft_apply_apply, add_apply,
      AlternatingMap.domDomCongr_apply] at hval
    have hvc : (fun i ↦ vecProj K m (Matrix.vecCons x w i)) =
        Matrix.vecCons x.vec (fun i ↦ vecProj K m (w i)) := by
      funext i; cases i using Fin.cases <;> rfl
    rw [hvc, hval]
    ring

/-- Under `cochainSplitEquiv`, the Chevalley–Eilenberg differential `ceDiff K _ (n + 1)` acts as
`(α, β) ↦ (-wedgeSymp K m n β, 0)`. -/
theorem cochainSplitEquiv_ceDiff (n : ℕ)
    (φ : Cochain K (SymplecticHeisenbergLie K m) (n + 1)) :
    cochainSplitEquiv K m (n + 1) (ceDiff K (SymplecticHeisenbergLie K m) (n + 1) φ) =
      (-wedgeSymp K m n (cochainSplitEquiv K m n φ).2, 0) := by
  have hdecomp : φ = (cochainSplitEquiv K m n φ).1.compLinearMap (vecProj K m) +
      zWedgePullback K m n (cochainSplitEquiv K m n φ).2 :=
    ((cochainSplitEquiv K m n).left_inv φ).symm
  conv_lhs => rw [hdecomp]
  rw [map_add, ceDiff_pullback_eq_zero, zero_add, ceDiff_zWedgePullback]
  ext v
  · simp
  · simp

private noncomputable def prodQuotEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] (S : Submodule K M₁) :
    ((M₁ × M₂) ⧸ Submodule.prod S (⊥ : Submodule K M₂)) ≃ₗ[K] (M₁ ⧸ S) × M₂ :=
  let P : Submodule K (M₁ × M₂) := Submodule.prod S ⊥
  let f : (M₁ × M₂) ⧸ P →ₗ[K] (M₁ ⧸ S) × M₂ :=
    P.liftQ (LinearMap.prod (S.mkQ.comp (LinearMap.fst K M₁ M₂)) (LinearMap.snd K M₁ M₂))
      (by
        rintro ⟨x, y⟩ hxy
        rcases Submodule.mem_prod.mp hxy with ⟨hx, hy⟩
        rw [Submodule.mem_bot] at hy
        rw [LinearMap.mem_ker]
        apply Prod.ext
        · change S.mkQ x = 0
          exact (Submodule.Quotient.mk_eq_zero S).mpr hx
        · exact hy)
  let g : (M₁ ⧸ S) × M₂ →ₗ[K] (M₁ × M₂) ⧸ P :=
    LinearMap.coprod
      (S.liftQ (P.mkQ.comp (LinearMap.inl K M₁ M₂))
        (by
          intro x hx
          simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.inl_apply,
            Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact Submodule.mem_prod.mpr ⟨hx, Submodule.zero_mem _⟩))
      (P.mkQ.comp (LinearMap.inr K M₁ M₂))
  have hg_apply : ∀ (x : M₁) (y : M₂), g (S.mkQ x, y) = P.mkQ (x, y) := fun x y ↦ by
    have hsplit : (S.mkQ x, y) = (S.mkQ x, 0) + (0, y) := by ext <;> simp
    rw [hsplit, map_add]
    have h1 : g (S.mkQ x, 0) = P.mkQ (x, 0) := by
      simp only [g, LinearMap.coprod_apply, map_zero, add_zero]
      rfl
    have h2 : g (0, y) = P.mkQ (0, y) := by
      simp only [g, LinearMap.coprod_apply, map_zero, zero_add, LinearMap.comp_apply,
        LinearMap.inr_apply]
    rw [h1, h2, ← map_add]
    congr 1; ext <;> simp
  LinearEquiv.ofLinearMap f g
    (by
      refine LinearMap.ext fun p ↦ ?_
      rcases p with ⟨q, y⟩
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective S q
      change f (g (S.mkQ x, y)) = (S.mkQ x, y)
      rw [hg_apply]
      rfl)
    (by
      refine LinearMap.ext fun q ↦ ?_
      obtain ⟨⟨x, y⟩, rfl⟩ := Submodule.mkQ_surjective P q
      change g (f (P.mkQ (x, y))) = P.mkQ (x, y)
      exact hg_apply x y)

private noncomputable def ceCocycleSplitEquiv (n : ℕ) :
    LinearMap.ker (ceDiff K (SymplecticHeisenbergLie K m) (n + 1)) ≃ₗ[K]
      AltForm K (2 * m) (n + 1) × LinearMap.ker (wedgeSymp K m n) where
  toFun φ :=
    ((cochainSplitEquiv K m n φ.val).1,
     ⟨(cochainSplitEquiv K m n φ.val).2, by
        have hker := cochainSplitEquiv_ceDiff K m n φ.val
        rw [LinearMap.mem_ker.mp φ.property, map_zero] at hker
        have h1 := congrArg Prod.fst hker
        simpa [LinearMap.mem_ker] using h1.symm⟩)
  invFun p :=
    ⟨(cochainSplitEquiv K m n).symm (p.1, p.2.val), by
      rw [LinearMap.mem_ker]
      apply (cochainSplitEquiv K m (n + 1)).injective
      rw [cochainSplitEquiv_ceDiff, LinearEquiv.apply_symm_apply, map_zero]
      have hp : wedgeSymp K m n p.2.val = 0 := LinearMap.mem_ker.mp p.2.property
      simp [hp]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := Subtype.ext ((cochainSplitEquiv K m n).left_inv φ.val)
  right_inv p := by rcases p with ⟨α, ⟨β, hβ⟩⟩; ext <;> simp

/-- Universal degree-`1` cohomology decomposition of `SymplecticHeisenbergLie K m` over any
commutative ring `K`. -/
noncomputable def ceCohomologyOneEquiv :
    ceCohomology K m 1 ≃ₗ[K]
      AltForm K (2 * m) 1 × LinearMap.ker (wedgeSymp K m 0) :=
  (Submodule.quotEquivOfEqBot (ceCoboundary K m 1) (by
    rw [ceCoboundary_succ, LinearMap.range_eq_bot]
    ext ω v
    simp)).trans (ceCocycleSplitEquiv K m 0)

private lemma ceCoboundary_map_ceCocycleSplitEquiv (k : ℕ) :
    (ceCoboundary K m (k + 2)).map (ceCocycleSplitEquiv K m (k + 1)).toLinearMap =
      Submodule.prod (LinearMap.range (wedgeSymp K m k)) ⊥ := by
  ext ⟨α, ⟨β, hβ⟩⟩
  simp only [Submodule.mem_map, ceCoboundary_succ, LinearMap.mem_range, Submodule.mem_prod,
    Submodule.mem_bot]
  constructor
  · rintro ⟨_, ⟨ψ, rfl⟩, heq⟩
    have hdiff := cochainSplitEquiv_ceDiff K m k ψ
    have hfst : -wedgeSymp K m k (cochainSplitEquiv K m k ψ).2 = α := by
      have h : (cochainSplitEquiv K m (k + 1)
          (ceDiff K (SymplecticHeisenbergLie K m) (k + 1) ψ)).1 = α :=
        congrArg Prod.fst heq
      rw [hdiff] at h
      exact h
    have hsnd : (0 : AltForm K (2 * m) (k + 1)) = β := by
      have h : (cochainSplitEquiv K m (k + 1)
          (ceDiff K (SymplecticHeisenbergLie K m) (k + 1) ψ)).2 = β :=
        congrArg (fun p ↦ p.2.val) heq
      rw [hdiff] at h
      exact h
    refine ⟨⟨-(cochainSplitEquiv K m k ψ).2, by rw [map_neg, hfst]⟩, Subtype.ext hsnd.symm⟩
  · rintro ⟨⟨γ, hγ⟩, hβ0⟩
    have hβz : β = 0 := congrArg Subtype.val hβ0
    let ψ : Cochain K (SymplecticHeisenbergLie K m) (k + 1) :=
      (cochainSplitEquiv K m k).symm (0, -γ)
    refine ⟨ceDiffCocycle K m (k + 1) ψ, ⟨ψ, rfl⟩, ?_⟩
    have hdiff := cochainSplitEquiv_ceDiff K m k ψ
    simp only [ψ, LinearEquiv.apply_symm_apply, map_neg, neg_neg, hγ] at hdiff
    apply Prod.ext
    · change (cochainSplitEquiv K m (k + 1)
        (ceDiff K (SymplecticHeisenbergLie K m) (k + 1) ψ)).1 = α
      rw [hdiff]
    · apply Subtype.ext
      change (cochainSplitEquiv K m (k + 1)
        (ceDiff K (SymplecticHeisenbergLie K m) (k + 1) ψ)).2 = β
      rw [hdiff, hβz]

/-- Universal higher-degree (`q = k + 2 ≥ 2`) cohomology decomposition of
`SymplecticHeisenbergLie K m` over any commutative ring `K`. -/
noncomputable def ceCohomologySuccSuccEquiv (k : ℕ) :
    ceCohomology K m (k + 2) ≃ₗ[K]
      (AltForm K (2 * m) (k + 2) ⧸ LinearMap.range (wedgeSymp K m k)) ×
        LinearMap.ker (wedgeSymp K m (k + 1)) :=
  (Submodule.Quotient.equiv (ceCoboundary K m (k + 2))
    (Submodule.prod (LinearMap.range (wedgeSymp K m k)) ⊥)
    (ceCocycleSplitEquiv K m (k + 1))
    (ceCoboundary_map_ceCocycleSplitEquiv K m k)).trans
    (prodQuotEquiv K (M₂ := LinearMap.ker (wedgeSymp K m (k + 1)))
      (LinearMap.range (wedgeSymp K m k)))


/-- First component of `ceCohomologyOneEquiv` on a `1`-cocycle class. -/
@[simp]
theorem ceCohomologyOneEquiv_mk_fst
    (φ : LinearMap.ker (ceDiff K (SymplecticHeisenbergLie K m) 1)) :
    (ceCohomologyOneEquiv K m (ceCohomologyMk K m 1 φ)).1 =
      φ.val.compLinearMap (vecIncl K m) := by rfl

/-- Second component of `ceCohomologyOneEquiv` on a `1`-cocycle class. -/
@[simp]
theorem ceCohomologyOneEquiv_mk_snd
    (φ : LinearMap.ker (ceDiff K (SymplecticHeisenbergLie K m) 1)) :
    ((ceCohomologyOneEquiv K m (ceCohomologyMk K m 1 φ)).2 : AltForm K (2 * m) 0) =
      (φ.val.curryLeft (centralGen K m)).compLinearMap (vecIncl K m) := by rfl

/-- First component of `ceCohomologySuccSuccEquiv` on a `(k + 2)`-cocycle class. -/
@[simp]
theorem ceCohomologySuccSuccEquiv_mk_fst (k : ℕ)
    (φ : LinearMap.ker (ceDiff K (SymplecticHeisenbergLie K m) (k + 2))) :
    (ceCohomologySuccSuccEquiv K m k (ceCohomologyMk K m (k + 2) φ)).1 =
      Submodule.Quotient.mk (φ.val.compLinearMap (vecIncl K m)) := by rfl

/-- Second component of `ceCohomologySuccSuccEquiv` on a `(k + 2)`-cocycle class. -/
@[simp]
theorem ceCohomologySuccSuccEquiv_mk_snd (k : ℕ)
    (φ : LinearMap.ker (ceDiff K (SymplecticHeisenbergLie K m) (k + 2))) :
    ((ceCohomologySuccSuccEquiv K m k (ceCohomologyMk K m (k + 2) φ)).2 :
        AltForm K (2 * m) (k + 1)) =
      (φ.val.curryLeft (centralGen K m)).compLinearMap (vecIncl K m) := by rfl

end CochainSplitting

/-! ### Part 3: Low-Degree Bridges (`q = 1, 2`) to `firstCohomology` and `secondCohomology` -/

section LowDegreeBridges

variable (K : Type u) [CommRing K] (m : ℕ)

private def cochainOneToLie :
    Cochain K (SymplecticHeisenbergLie K m) 1 ≃ₗ[K]
      LieModule.Cohomology.oneCochain K (SymplecticHeisenbergLie K m)
        (TrivialLieModule K (SymplecticHeisenbergLie K m) K) :=
  (cochainTrivEquiv K (SymplecticHeisenbergLie K m) 1).trans
    (TauCeti.LieModule.Cohomology.oneCochainEquiv K (SymplecticHeisenbergLie K m)
      (TrivialLieModule K (SymplecticHeisenbergLie K m) K))

private lemma cochainOneToLie_apply (φ : Cochain K (SymplecticHeisenbergLie K m) 1)
    (x : SymplecticHeisenbergLie K m) :
    TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K (cochainOneToLie K m φ x) =
      φ ![x] := by
  simp [cochainOneToLie, TauCeti.LieModule.Cohomology.oneCochainEquiv_apply, cochainTrivEquiv_apply]

private lemma mem_oneCocycle_cochainOneToLie_iff (φ : Cochain K (SymplecticHeisenbergLie K m) 1) :
    cochainOneToLie K m φ ∈
      TauCeti.LieModule.Cohomology.oneCocycle K (SymplecticHeisenbergLie K m)
        (TrivialLieModule K (SymplecticHeisenbergLie K m) K) ↔
      φ ∈ LinearMap.ker (ceDiff K (SymplecticHeisenbergLie K m) 1) := by
  rw [TauCeti.LieModule.Cohomology.mem_oneCocycle_iff, LinearMap.mem_ker]
  constructor
  · intro h
    ext v
    have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hv, ceDiff_one_apply, zero_apply, neg_eq_zero, ← cochainOneToLie_apply]
    have hxy := h (v 0) (v 1)
    simp only [trivial_lie_zero, sub_self] at hxy
    rw [hxy, map_zero]
  · intro h x y
    simp only [trivial_lie_zero, sub_self]
    apply (TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K).injective
    rw [map_zero, cochainOneToLie_apply]
    have hv := DFunLike.congr_fun h ![x, y]
    rw [ceDiff_one_apply, zero_apply, neg_eq_zero] at hv
    exact hv

/-- Canonical `K`-linear equivalence between scalar Chevalley–Eilenberg `1`-cocycles and
`TauCeti.LieModule.Cohomology.oneCocycle` with trivial coefficients. -/
def ceOneCocycleEquiv :
    LinearMap.ker (ceDiff K (SymplecticHeisenbergLie K m) 1) ≃ₗ[K]
      TauCeti.LieModule.Cohomology.oneCocycle K (SymplecticHeisenbergLie K m)
        (TrivialLieModule K (SymplecticHeisenbergLie K m) K) where
  toFun φ := ⟨cochainOneToLie K m φ.val,
      (mem_oneCocycle_cochainOneToLie_iff K m φ.val).mpr φ.property⟩
  invFun f := ⟨(cochainOneToLie K m).symm f.val,
    (mem_oneCocycle_cochainOneToLie_iff K m _).mp (by simp)⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv φ := Subtype.ext ((cochainOneToLie K m).left_inv φ.val)
  right_inv f := Subtype.ext ((cochainOneToLie K m).right_inv f.val)

/-- Pointwise evaluation of `ceOneCocycleEquiv`. -/
@[simp]
theorem ceOneCocycleEquiv_apply
    (φ : LinearMap.ker (ceDiff K (SymplecticHeisenbergLie K m) 1))
    (x : SymplecticHeisenbergLie K m) :
    TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K
        ((ceOneCocycleEquiv K m φ).val x) =
      φ.val ![x] :=
  cochainOneToLie_apply K m φ.val x

/-- Pointwise evaluation of `(ceOneCocycleEquiv K m).symm`. -/
@[simp]
theorem ceOneCocycleEquiv_symm_apply
    (f : TauCeti.LieModule.Cohomology.oneCocycle K (SymplecticHeisenbergLie K m)
      (TrivialLieModule K (SymplecticHeisenbergLie K m) K))
    (x : SymplecticHeisenbergLie K m) :
    ((ceOneCocycleEquiv K m).symm f).val ![x] =
      TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K (f.val x) := by
  have h := ceOneCocycleEquiv_apply K m ((ceOneCocycleEquiv K m).symm f) x
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- Canonical `K`-linear equivalence between degree-`1` scalar Chevalley–Eilenberg cohomology
`ceCohomology K m 1` and `TauCeti.LieModule.Cohomology.firstCohomology` with trivial coefficients
over any commutative ring `K`. -/
noncomputable def ceCohomologyOneEquivFirstCohomology :
    ceCohomology K m 1 ≃ₗ[K]
      TauCeti.LieModule.Cohomology.firstCohomology K (SymplecticHeisenbergLie K m)
        (TrivialLieModule K (SymplecticHeisenbergLie K m) K) :=
  LinearEquiv.ofLinearMap
    ((ceCoboundary K m 1).liftQ
      ((TauCeti.LieModule.Cohomology.firstCohomologyMk K (SymplecticHeisenbergLie K m)
        (TrivialLieModule K (SymplecticHeisenbergLie K m) K)).comp
        (ceOneCocycleEquiv K m).toLinearMap) <| by
        have h1 : ceCoboundary K m 1 = ⊥ := by
          rw [ceCoboundary_succ, LinearMap.range_eq_bot]; ext ω v; simp
        rw [h1]
        exact bot_le)
    (TauCeti.LieModule.Cohomology.firstCohomologyLift K (SymplecticHeisenbergLie K m)
      (TrivialLieModule K (SymplecticHeisenbergLie K m) K)
      ((ceCohomologyMk K m 1).comp (ceOneCocycleEquiv K m).symm.toLinearMap) fun c ↦ by
        have hc : TauCeti.LieModule.Cohomology.d₀₁Cocycle K (SymplecticHeisenbergLie K m)
            (TrivialLieModule K (SymplecticHeisenbergLie K m) K) c = 0 := by
          ext x
          rw [TauCeti.LieModule.Cohomology.d₀₁Cocycle_coe,
            TauCeti.LieModule.Cohomology.d₀₁_apply, trivial_lie_zero]
          rfl
        rw [hc, map_zero])
    (LinearMap.ext fun q ↦ by
      obtain ⟨f, rfl⟩ := TauCeti.LieModule.Cohomology.firstCohomologyMk_surjective K
        (SymplecticHeisenbergLie K m) (TrivialLieModule K (SymplecticHeisenbergLie K m) K) q
      simp only [LinearMap.comp_apply, LinearMap.id_apply,
        TauCeti.LieModule.Cohomology.firstCohomologyLift_mk, ceCohomologyMk_def,
        Submodule.mkQ_apply, Submodule.liftQ_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply])
    (LinearMap.ext fun q ↦ by
      obtain ⟨φ, rfl⟩ := (ceCoboundary K m 1).mkQ_surjective q
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply,
        Submodule.liftQ_apply, TauCeti.LieModule.Cohomology.firstCohomologyLift_mk,
        ceCohomologyMk_def, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply])

/-- Evaluation of `ceCohomologyOneEquivFirstCohomology` on a `1`-cocycle class. -/
@[simp]
theorem ceCohomologyOneEquivFirstCohomology_mk
    (φ : LinearMap.ker (ceDiff K (SymplecticHeisenbergLie K m) 1)) :
    ceCohomologyOneEquivFirstCohomology K m (ceCohomologyMk K m 1 φ) =
      TauCeti.LieModule.Cohomology.firstCohomologyMk K (SymplecticHeisenbergLie K m)
        (TrivialLieModule K (SymplecticHeisenbergLie K m) K) (ceOneCocycleEquiv K m φ) := by
  rw [ceCohomologyOneEquivFirstCohomology, LinearEquiv.coe_ofLinearMap, ceCohomologyMk_def,
    Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

private def cochainTwoToLie :
    Cochain K (SymplecticHeisenbergLie K m) 2 ≃ₗ[K]
      LieModule.Cohomology.twoCochain K (SymplecticHeisenbergLie K m)
        (TrivialLieModule K (SymplecticHeisenbergLie K m) K) :=
  (cochainTrivEquiv K (SymplecticHeisenbergLie K m) 2).trans
    (TauCeti.LieModule.Cohomology.twoCochainEquiv K (SymplecticHeisenbergLie K m)
      (TrivialLieModule K (SymplecticHeisenbergLie K m) K))

private lemma cochainTwoToLie_apply (ω : Cochain K (SymplecticHeisenbergLie K m) 2)
    (x y : SymplecticHeisenbergLie K m) :
    TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K (cochainTwoToLie K m ω x y) =
      ω ![x, y] := by
  simp [cochainTwoToLie, TauCeti.LieModule.Cohomology.twoCochainEquiv_apply, cochainTrivEquiv_apply]

private lemma mem_twoCocycle_cochainTwoToLie_iff (ω : Cochain K (SymplecticHeisenbergLie K m) 2) :
    cochainTwoToLie K m ω ∈
      LieModule.Cohomology.twoCocycle K (SymplecticHeisenbergLie K m)
        (TrivialLieModule K (SymplecticHeisenbergLie K m) K) ↔
      ω ∈ LinearMap.ker (ceDiff K (SymplecticHeisenbergLie K m) 2) := by
  rw [LieModule.Cohomology.mem_twoCocycle_iff, LinearMap.mem_ker]
  constructor
  · intro h
    ext v
    have hv : v = ![v 0, v 1, v 2] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hv, ceDiff_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, cochainTrivEquiv_symm_apply]
    have h0 : LieModule.Cohomology.d₂₃ K (SymplecticHeisenbergLie K m)
        (TrivialLieModule K (SymplecticHeisenbergLie K m) K)
        (cochainTwoToLie K m ω) (v 0) (v 1) (v 2) = 0 := by rw [h]; simp
    rw [cochainTwoToLie, LinearEquiv.trans_apply,
      TauCeti.LieModule.Cohomology.d₂₃_twoCochainEquiv] at h0
    rw [h0, map_zero]; rfl
  · intro h
    ext x y z
    simp only [LinearMap.zero_apply]
    apply (TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K).injective
    rw [map_zero, cochainTwoToLie, LinearEquiv.trans_apply,
      TauCeti.LieModule.Cohomology.d₂₃_twoCochainEquiv]
    have hv := DFunLike.congr_fun h ![x, y, z]
    rw [ceDiff_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, cochainTrivEquiv_symm_apply] at hv
    exact hv

/-- Canonical `K`-linear equivalence between scalar Chevalley–Eilenberg `2`-cocycles and
`LieModule.Cohomology.twoCocycle` with trivial coefficients. -/
def ceTwoCocycleEquiv :
    LinearMap.ker (ceDiff K (SymplecticHeisenbergLie K m) 2) ≃ₗ[K]
      LieModule.Cohomology.twoCocycle K (SymplecticHeisenbergLie K m)
        (TrivialLieModule K (SymplecticHeisenbergLie K m) K) where
  toFun ω := ⟨cochainTwoToLie K m ω.val,
      (mem_twoCocycle_cochainTwoToLie_iff K m ω.val).mpr ω.property⟩
  invFun c := ⟨(cochainTwoToLie K m).symm c.val,
    (mem_twoCocycle_cochainTwoToLie_iff K m _).mp (by simp)⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv ω := Subtype.ext ((cochainTwoToLie K m).left_inv ω.val)
  right_inv c := Subtype.ext ((cochainTwoToLie K m).right_inv c.val)

/-- Pointwise evaluation of `ceTwoCocycleEquiv`. -/
@[simp]
theorem ceTwoCocycleEquiv_apply
    (ω : LinearMap.ker (ceDiff K (SymplecticHeisenbergLie K m) 2))
    (x y : SymplecticHeisenbergLie K m) :
    TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K
        ((ceTwoCocycleEquiv K m ω).val x y) =
      ω.val ![x, y] :=
  cochainTwoToLie_apply K m ω.val x y

/-- Pointwise evaluation of `(ceTwoCocycleEquiv K m).symm`. -/
@[simp]
theorem ceTwoCocycleEquiv_symm_apply
    (c : LieModule.Cohomology.twoCocycle K (SymplecticHeisenbergLie K m)
      (TrivialLieModule K (SymplecticHeisenbergLie K m) K))
    (x y : SymplecticHeisenbergLie K m) :
    ((ceTwoCocycleEquiv K m).symm c).val ![x, y] =
      TrivialLieModule.equiv K (SymplecticHeisenbergLie K m) K (c.val x y) := by
  have h := ceTwoCocycleEquiv_apply K m ((ceTwoCocycleEquiv K m).symm c) x y
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

private lemma ceTwoCocycleEquiv_ceDiffCocycle (φ : Cochain K (SymplecticHeisenbergLie K m) 1) :
    ceTwoCocycleEquiv K m (ceDiffCocycle K m 1 φ) =
      LieModule.Cohomology.d₁₂Cocycle K (SymplecticHeisenbergLie K m)
        (TrivialLieModule K (SymplecticHeisenbergLie K m) K) (cochainOneToLie K m φ) := by
  apply Subtype.ext
  rw [LieModule.Cohomology.coe_d₁₂Cocycle]
  change cochainTwoToLie K m (ceDiffCocycle K m 1 φ).val = _
  rw [coe_ceDiffCocycle, cochainTwoToLie, LinearEquiv.trans_apply, ceDiff_def,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, TauCeti.LieModule.Cohomology.twoCochainEquiv_d_one]
  rfl

/-- Canonical `K`-linear equivalence between degree-`2` scalar Chevalley–Eilenberg cohomology
`ceCohomology K m 2` and `LieModule.Cohomology.secondCohomology` with trivial coefficients over any
commutative ring `K`. -/
noncomputable def ceCohomologyTwoEquivSecondCohomology :
    ceCohomology K m 2 ≃ₗ[K]
      LieModule.Cohomology.secondCohomology K (SymplecticHeisenbergLie K m)
        (TrivialLieModule K (SymplecticHeisenbergLie K m) K) :=
  Submodule.Quotient.equiv (ceCoboundary K m 2)
    (LieModule.Cohomology.twoCoboundary K (SymplecticHeisenbergLie K m)
      (TrivialLieModule K (SymplecticHeisenbergLie K m) K))
    (ceTwoCocycleEquiv K m) <| by
    ext c
    simp only [Submodule.mem_map, ceCoboundary_succ, LinearMap.mem_range,
      LieModule.Cohomology.mem_twoCoboundary_iff, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩
      exact ⟨cochainOneToLie K m φ, (ceTwoCocycleEquiv_ceDiffCocycle K m φ).symm⟩
    · rintro ⟨f, rfl⟩
      refine ⟨ceDiffCocycle K m 1 ((cochainOneToLie K m).symm f), ⟨_, rfl⟩, ?_⟩
      rw [ceTwoCocycleEquiv_ceDiffCocycle, LinearEquiv.apply_symm_apply]

/-- Evaluation of `ceCohomologyTwoEquivSecondCohomology` on a `2`-cocycle class. -/
@[simp]
theorem ceCohomologyTwoEquivSecondCohomology_mk
    (ω : LinearMap.ker (ceDiff K (SymplecticHeisenbergLie K m) 2)) :
    ceCohomologyTwoEquivSecondCohomology K m (ceCohomologyMk K m 2 ω) =
      LieModule.Cohomology.secondCohomologyMk K (SymplecticHeisenbergLie K m)
        (TrivialLieModule K (SymplecticHeisenbergLie K m) K) (ceTwoCocycleEquiv K m ω) := by
  rw [LieModule.Cohomology.secondCohomologyMk_def]
  rfl

end LowDegreeBridges

end LieAlgebra.SymplecticHeisenbergLie
