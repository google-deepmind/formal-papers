module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import PaperLib.Algebra.TensorProduct.Module
public import PaperLib.RepresentationTheory.AlgebraRepresentation.RepresentationTrace

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Flat.Basic
import PaperLib.RepresentationTheory.AlgebraRepresentation.BrauerNesbitt
import PaperLib.RepresentationTheory.AlgebraRepresentation.SchurSplit
import TauCeti.LinearAlgebra.LinearMap.BaseChange

/-!
# Two-Dimensional Trace Recovery and Modular Brauer–Nesbitt Rigidity

This module establishes characteristic-free two-dimensional trace recovery from quadratic
annihilation and nonzero determinant, finite-dimensional base-change descent for module
homomorphisms, and complete two-dimensional modular Brauer–Nesbitt rigidity over finite prime
fields $\mathbb{F}_p = \mathbb{Z}/p\mathbb{Z}$ (valid for all primes $p$, including $p = 2$).

## Main results

* `PaperLib.RepresentationTheory.trace_eq_of_sq_sub_smul_add_det`:
  if $T \in \mathrm{End}_k(V)$ on a $2$-dimensional $k$-vector space satisfies
  $T^2 - a T + q \cdot \mathrm{id}_V = 0$ and $\det(T) = q \neq 0$, then $\mathrm{tr}(T) = a$.
* `PaperLib.RepresentationTheory.exists_nonzero_linearMap_of_baseChange`:
  descent of nonzero $(K \otimes_k A)$-linear maps $K \otimes_k M \to K \otimes_k N$ to
  nonzero $A$-linear maps $M \to_A N$ for finite-dimensional modules over a field $k$.
* `PaperLib.RepresentationTheory.nonempty_linearEquiv_of_repTrace_eq_of_isSimple_finrank_two`:
  two $2$-dimensional left $A$-modules over $\mathbb{F}_p$ with equal representation traces, one
  of which is simple, are both simple and $A$-linearly isomorphic.
* `PaperLib.RepresentationTheory.nonempty_linearEquiv_of_trace_eq_of_isSimple_finrank_two`:
  group/monoid representation corollary over $\mathbb{F}_p$.

## References

* C. W. Curtis and I. Reiner, *Representation Theory of Finite Groups and Associative Algebras*,
  Wiley-Interscience, 1962 (Brauer–Nesbitt theorem).
-/

public section

open scoped TensorProduct

namespace PaperLib.RepresentationTheory

/-! ### 1. Two-dimensional trace recovery from quadratic annihilation and determinant -/

section TraceRecovery

private theorem charpoly_eq_toMatrix_charpoly {k V ι : Type*} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι = Module.finrank k V) (b : Module.Basis ι k V) (T : V →ₗ[k] V) :
    T.charpoly = (LinearMap.toMatrix b b T).charpoly := by
  let b₀ := Module.Free.chooseBasis k V
  let e : Module.Free.ChooseBasisIndex k V ≃ ι :=
    (Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_basis b₀, ← hcard])).trans
      (Fintype.equivFinOfCardEq (rfl : Fintype.card ι = Fintype.card ι)).symm
  let b₀' : Module.Basis ι k V := b₀.reindex e
  have hchar₀ : T.charpoly = (LinearMap.toMatrix b₀' b₀' T).charpoly := by
    rw [LinearMap.charpoly_def]
    have hmat : LinearMap.toMatrix b₀' b₀' T =
        Matrix.reindex e e (LinearMap.toMatrix b₀ b₀ T) := by
      ext i j
      simp [b₀', LinearMap.toMatrix_apply]
    rw [hmat, Matrix.charpoly_reindex]
  let P := b.toMatrix b₀'
  let Q := b₀'.toMatrix b
  have hmul : LinearMap.toMatrix b₀' b₀' T = Q * LinearMap.toMatrix b b T * P := by
    calc LinearMap.toMatrix b₀' b₀' T
        = LinearMap.toMatrix b₀' b₀' (LinearMap.id ∘ₗ (T ∘ₗ LinearMap.id)) := rfl
      _ = LinearMap.toMatrix b b₀' LinearMap.id *
            (LinearMap.toMatrix b b T * LinearMap.toMatrix b₀' b LinearMap.id) := by
          rw [LinearMap.toMatrix_comp b₀' b b₀' LinearMap.id (T ∘ₗ LinearMap.id),
            LinearMap.toMatrix_comp b₀' b b T LinearMap.id]
      _ = Q * LinearMap.toMatrix b b T * P := by
          rw [LinearMap.toMatrix_id_eq_basis_toMatrix, LinearMap.toMatrix_id_eq_basis_toMatrix,
            Matrix.mul_assoc]
  rw [hchar₀, hmul, Matrix.charpoly_mul_comm (Q * LinearMap.toMatrix b b T) P,
    ← Matrix.mul_assoc, Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self,
    Matrix.one_mul]

/-- **Two-dimensional trace recovery**: if $T \in \mathrm{End}_k(V)$ on a $2$-dimensional
$k$-vector space satisfies $T^2 - a T + q \cdot \mathrm{id}_V = 0$ and $\det(T) = q \neq 0$, then
$\mathrm{tr}(T) = a$. -/
theorem trace_eq_of_sq_sub_smul_add_det {k : Type*} [Field k] {V : Type*}
    [AddCommGroup V] [Module k V] (hdim : Module.finrank k V = 2) {T : V →ₗ[k] V} {a q : k}
    (hq : q ≠ 0) (hpoly : T ^ 2 - a • T + q • (1 : V →ₗ[k] V) = 0)
    (hdet : LinearMap.det T = q) :
    LinearMap.trace k V T = a := by
  have : FiniteDimensional k V := Module.finite_of_finrank_pos (by omega)
  let e : Module.Free.ChooseBasisIndex k V ≃ Fin 2 :=
    Fintype.equivFinOfCardEq
      (by rw [← Module.finrank_eq_card_basis (Module.Free.chooseBasis k V), hdim])
  let b : Module.Basis (Fin 2) k V := (Module.Free.chooseBasis k V).reindex e
  let M : Matrix (Fin 2) (Fin 2) k := LinearMap.toMatrix b b T
  have hchar : T.charpoly = M.charpoly :=
    charpoly_eq_toMatrix_charpoly (by simp [hdim]) b T
  have haeval : Polynomial.aeval T T.charpoly = 0 := LinearMap.aeval_self_charpoly T
  rw [hchar, Matrix.charpoly_fin_two, map_add, map_sub, map_pow, map_mul,
    Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    ← LinearMap.trace_eq_matrix_trace k b T, LinearMap.det_toMatrix b T, hdet] at haeval
  simp only [smul_mul_assoc, one_mul] at haeval
  have hsub : (a - LinearMap.trace k V T) • T = 0 := by
    have h0 := sub_eq_zero.mpr (haeval.trans hpoly.symm)
    have h1 : (T ^ 2 - LinearMap.trace k V T • T + q • (1 : V →ₗ[k] V)) -
        (T ^ 2 - a • T + q • (1 : V →ₗ[k] V)) = (a - LinearMap.trace k V T) • T := by
      rw [sub_smul]; abel
    rwa [h1] at h0
  have hunitM : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr
    (by rw [LinearMap.det_toMatrix, hdet]; exact isUnit_iff_ne_zero.mpr hq)
  have hunitT : IsUnit T := by
    simpa [M] using hunitM.map (LinearMap.toMatrixAlgEquiv b).symm
  obtain ⟨u, hu⟩ := hunitT
  have h1 : (a - LinearMap.trace k V T) • (1 : V →ₗ[k] V) = 0 := by
    calc (a - LinearMap.trace k V T) • (1 : V →ₗ[k] V)
        = ((a - LinearMap.trace k V T) • T) * (u⁻¹ : (V →ₗ[k] V)ˣ) := by
          rw [← hu, Algebra.smul_mul_assoc, Units.mul_inv]
      _ = 0 := by rw [hsub, zero_mul]
  have hb0 := LinearMap.congr_fun h1 (b 0)
  rw [LinearMap.smul_apply, one_apply_eq_self, LinearMap.zero_apply, smul_eq_zero] at hb0
  exact (sub_eq_zero.mp (hb0.resolve_right (b.ne_zero 0))).symm

end TraceRecovery

/-! ### 2. Homomorphism descent under base change -/

section HomDescent

private def commDefect (k : Type*) {A M N : Type*} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N] (a : A) :
    (M →ₗ[k] N) →ₗ[k] (M →ₗ[k] N) where
  toFun ψ :=
    { toFun := fun m ↦ ψ (a • m) - a • ψ m
      map_add' := fun x y ↦ by simp only [smul_add, map_add]; abel
      map_smul' := fun c m ↦ by
        simp only [smul_comm a c, map_smul, RingHom.id_apply, smul_sub] }
  map_add' ψ₁ ψ₂ := LinearMap.ext fun m ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, smul_add]; abel
  map_smul' c ψ := LinearMap.ext fun m ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_comm a c, smul_sub]

/-- **Base-change descent of nonzero $A$-module homomorphisms**: if $M, N$ are
finite-dimensional left $A$-modules over a field $k$ and $K / k$ is a field extension admitting a
nonzero $(K \otimes_k A)$-linear map $K \otimes_k M \to K \otimes_k N$, then there exists a
nonzero $A$-linear map $M \to_A N$. -/
theorem exists_nonzero_linearMap_of_baseChange
    {k : Type*} {K : Type*} {A : Type*} {M : Type*} {N : Type*}
    [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [FiniteDimensional k M]
    [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N] [FiniteDimensional k N] :
    let _ : Module (K ⊗[k] A) (K ⊗[k] M) := TauCeti.BialgebraModule.tensorPairModule k K M
    let _ : Module (K ⊗[k] A) (K ⊗[k] N) := TauCeti.BialgebraModule.tensorPairModule k K N
    (∃ Φ : (K ⊗[k] M) →ₗ[K ⊗[k] A] (K ⊗[k] N), Φ ≠ 0) → ∃ φ : M →ₗ[A] N, φ ≠ 0 := by
  classical
  let _ : Module (K ⊗[k] A) (K ⊗[k] M) := TauCeti.BialgebraModule.tensorPairModule k K M
  let _ : Module (K ⊗[k] A) (K ⊗[k] N) := TauCeti.BialgebraModule.tensorPairModule k K N
  have _ : IsScalarTower K (K ⊗[k] A) (K ⊗[k] M) :=
    TauCeti.BialgebraModule.baseChangeIsScalarTower k K M
  have _ : IsScalarTower K (K ⊗[k] A) (K ⊗[k] N) :=
    TauCeti.BialgebraModule.baseChangeIsScalarTower k K N
  dsimp only
  rintro ⟨Φ, hΦ⟩
  by_contra hno
  push Not at hno
  have hker : (⨅ a : A, LinearMap.ker (commDefect k (M := M) (N := N) a)) = ⊥ := by
    rw [eq_bot_iff]
    intro ψ hψ
    rw [Submodule.mem_iInf] at hψ
    let φ : M →ₗ[A] N :=
      { toFun := ψ
        map_add' := ψ.map_add
        map_smul' := fun a m ↦ by
          have ha := hψ a
          rw [LinearMap.mem_ker] at ha
          exact sub_eq_zero.mp (LinearMap.congr_fun ha m) }
    have h0 := hno φ
    ext m
    exact LinearMap.congr_fun h0 m
  have : FiniteDimensional k (M →ₗ[k] N) := Module.Finite.linearMap k k M N
  have hfin : ∃ F : Finset A,
      (⨅ a ∈ F, LinearMap.ker (commDefect k (M := M) (N := N) a)) = ⊥ := by
    let P : ℕ → Prop := fun n ↦ ∃ F : Finset A,
      Module.finrank k (↥(⨅ a ∈ F, LinearMap.ker (commDefect k (M := M) (N := N) a))) = n
    have hP : ∃ n, P n :=
      ⟨Module.finrank k ↥(⨅ a ∈ (∅ : Finset A), LinearMap.ker (commDefect k (M := M) (N := N) a)),
        ∅, rfl⟩
    let n₀ := Nat.find hP
    obtain ⟨F, hF⟩ := Nat.find_spec hP
    by_contra hne
    push Not at hne
    have hbot : (⨅ a ∈ F, LinearMap.ker (commDefect k (M := M) (N := N) a)) ≠ ⊥ := hne F
    obtain ⟨ψ, hψmem, hψne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hnot : ∃ a : A, ψ ∉ LinearMap.ker (commDefect k (M := M) (N := N) a) := by
      by_contra hall
      push Not at hall
      have hmem : ψ ∈ ⨅ a : A, LinearMap.ker (commDefect k (M := M) (N := N) a) := by
        rw [Submodule.mem_iInf]
        exact hall
      rw [hker] at hmem
      exact hψne hmem
    obtain ⟨a, ha⟩ := hnot
    let K₁ : Submodule k (M →ₗ[k] N) :=
      ⨅ b ∈ F, LinearMap.ker (commDefect k (M := M) (N := N) b)
    let K₂ : Submodule k (M →ₗ[k] N) :=
      ⨅ b ∈ insert a F, LinearMap.ker (commDefect k (M := M) (N := N) b)
    have hle : K₂ ≤ K₁ := by
      refine le_iInf₂ fun b hb ↦ ?_
      exact biInf_le _ (Finset.mem_insert_of_mem hb)
    have hlt : K₂ < K₁ := by
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hmem₂ : ψ ∈ K₂ := heq ▸ hψmem
      simp only [K₂, Submodule.mem_iInf] at hmem₂
      exact ha (hmem₂ a (Finset.mem_insert_self a F))
    have hlt_fr : Module.finrank k K₂ < n₀ := by
      dsimp only [n₀]
      rw [← hF]
      exact Submodule.finrank_lt_finrank_of_lt hlt
    exact Nat.find_min hP hlt_fr ⟨insert a F, rfl⟩
  obtain ⟨F, hF⟩ := hfin
  let Δ : (M →ₗ[k] N) →ₗ[k] (F → (M →ₗ[k] N)) :=
    LinearMap.pi fun a ↦ commDefect k (M := M) (N := N) a.val
  have hΔinj : Function.Injective Δ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro ψ hψ
    rw [LinearMap.mem_ker] at hψ
    have hmem : ψ ∈ ⨅ a ∈ F, LinearMap.ker (commDefect k (M := M) (N := N) a) := by
      simp only [Submodule.mem_iInf]
      intro a ha
      exact LinearMap.mem_ker.mpr (congr_fun hψ ⟨a, ha⟩)
    rwa [hF] at hmem
  let e := LinearMap.baseChangeTensorHomEquiv (R := k) (A := K) (M := M) (N := N)
  let u : K ⊗[k] (M →ₗ[k] N) := e.symm (Φ.restrictScalars K)
  have hu : u ≠ 0 := by
    intro hu0
    apply hΦ
    have := congrArg e hu0
    rw [LinearEquiv.apply_symm_apply, map_zero] at this
    ext z
    exact LinearMap.congr_fun this z
  have hcomm : ∀ a : A, (commDefect k (M := M) (N := N) a).lTensor K u = 0 := by
    intro a
    apply e.injective
    rw [map_zero]
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul d m =>
      have key : ∀ v : K ⊗[k] (M →ₗ[k] N),
          e ((commDefect k (M := M) (N := N) a).lTensor K v) (d ⊗ₜ[k] m) =
            e v (d ⊗ₜ[k] (a • m)) - ((1 : K) ⊗ₜ[k] a) • e v (d ⊗ₜ[k] m) := by
        intro v
        induction v using TensorProduct.inductionOn with
        | tmul c ψ =>
          simp only [e, LinearMap.lTensor_tmul, LinearMap.baseChangeTensorHomEquiv_apply,
            LinearMap.baseChangeTensorHom_tmul, LinearMap.smul_apply, LinearMap.baseChange_tmul,
            commDefect, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.tmul_sub,
            TensorProduct.smul_tmul', smul_sub]
          rw [TauCeti.BialgebraModule.tensorPairModule_smul_tmul, one_smul]
        | add v₁ v₂ hv₁ hv₂ =>
          simp only [map_add, LinearMap.add_apply, smul_add, hv₁, hv₂]
          abel
      rw [key u]
      have hΦa := Φ.map_smul ((1 : K) ⊗ₜ[k] a) (d ⊗ₜ[k] m)
      have hsmul : ((1 : K) ⊗ₜ[k] a) • (d ⊗ₜ[k] m) = d ⊗ₜ[k] (a • m) := by
        simp [TauCeti.BialgebraModule.tensorPairModule_smul_tmul]
      have heu : ∀ w : K ⊗[k] M, e u w = Φ w := fun w ↦ by
        simp [u]
      rw [heu, heu, ← hsmul, hΦa, sub_self, LinearMap.zero_apply]
    | add x y hx hy => simp only [map_add, LinearMap.zero_apply] at hx hy ⊢; simp [hx, hy]
  have hΔu : (TensorProduct.piRight k K K (fun _ : F ↦ (M →ₗ[k] N))) (Δ.lTensor K u) = 0 := by
    funext ⟨a, ha⟩
    have hproj : ∀ v : K ⊗[k] (M →ₗ[k] N),
        (TensorProduct.piRight k K K (fun _ : F ↦ (M →ₗ[k] N))) (Δ.lTensor K v) ⟨a, ha⟩ =
          (commDefect k (M := M) (N := N) a).lTensor K v := by
      intro v
      induction v using TensorProduct.inductionOn with
      | tmul c ψ => simp [Δ]
      | add v₁ v₂ hv₁ hv₂ => rw [map_add, map_add, Pi.add_apply, hv₁, hv₂, map_add]
    rw [hproj u, hcomm a]
    rfl
  have hu0 : Δ.lTensor K u = 0 :=
    (TensorProduct.piRight k K K (fun _ : F ↦ (M →ₗ[k] N))).injective hΔu
  exact hu ((Module.Flat.lTensor_preserves_injective_linearMap Δ hΔinj)
    (hu0.trans (map_zero _).symm))

end HomDescent

/-! ### 3. Two-dimensional modular Brauer–Nesbitt rigidity over $\mathbb{F}_p$ -/

section ModularRigidity

universe v w w₁ w₂

open Polynomial

attribute [local instance] TauCeti.BialgebraModule.tensorPairModule
  TauCeti.BialgebraModule.tensorPairIsScalarTower
  TauCeti.BialgebraModule.baseChangeIsScalarTower

private theorem isSimpleModule_of_finrank_eq_one {K B V : Type*} [Field K] [Ring B] [Algebra K B]
    [AddCommGroup V] [Module K V] [Module B V] [IsScalarTower K B V]
    (hV : Module.finrank K V = 1) : IsSimpleModule B V := by
  rw [isSimpleModule_iff, isSimpleOrder_iff]
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (hV ▸ one_pos)
  refine ⟨⟨⊥, ⊤, bot_ne_top⟩, fun H ↦ ?_⟩
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (hV ▸ one_pos)
  let HK : Submodule K V := H.restrictScalars K
  have hle : Module.finrank K HK ≤ 1 := hV ▸ Submodule.finrank_le HK
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · left
    have hbot : HK = ⊥ := Submodule.finrank_eq_zero.mp h0
    exact SetLike.ext fun x ↦ by
      change x ∈ HK ↔ x ∈ (⊥ : Submodule B V)
      rw [hbot]; rfl
  · right
    have htop : HK = ⊤ := Submodule.eq_top_of_finrank_eq (h1.trans hV.symm)
    exact SetLike.ext fun x ↦ by
      change x ∈ HK ↔ x ∈ (⊤ : Submodule B V)
      rw [htop]; rfl

private theorem linearEquiv_of_nonzero_linearMap_of_isSimple {B M N : Type*} [Ring B]
    [AddCommGroup M] [Module B M] [IsSimpleModule B M]
    [AddCommGroup N] [Module B N] [IsSimpleModule B N]
    {φ : M →ₗ[B] N} (hφ : φ ≠ 0) : Nonempty (M ≃ₗ[B] N) := by
  have hker : LinearMap.ker φ = ⊥ := by
    rcases eq_bot_or_eq_top (LinearMap.ker φ) with h | h
    · exact h
    · exfalso; apply hφ; ext m
      exact LinearMap.mem_ker.mp (h ▸ Submodule.mem_top)
  have hrange : LinearMap.range φ = ⊤ := by
    rcases eq_bot_or_eq_top (LinearMap.range φ) with h | h
    · exfalso; apply hφ; ext m
      have hm : φ m ∈ (⊥ : Submodule B N) := h ▸ LinearMap.mem_range_self φ m
      rw [Submodule.mem_bot] at hm; exact hm
    · exact h
  exact ⟨LinearEquiv.ofBijective φ
    ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrange⟩⟩

private noncomputable def oneDimCharacter {K A S : Type*} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup S] [Module K S] [Module A S] [IsScalarTower K A S]
    (hS : Module.finrank K S = 1) : A →ₐ[K] K :=
  let v := Classical.choose (finrank_eq_one_iff'.mp hS)
  let c (a : A) := Classical.choose ((Classical.choose_spec (finrank_eq_one_iff'.mp hS)).2 (a • v))
  have hc (a : A) : c a • v = a • v :=
    Classical.choose_spec ((Classical.choose_spec (finrank_eq_one_iff'.mp hS)).2 (a • v))
  have hvne : v ≠ 0 := (Classical.choose_spec (finrank_eq_one_iff'.mp hS)).1
  { toFun := c
    map_one' := smul_left_injective K hvne (by dsimp only; rw [hc 1, one_smul, one_smul])
    map_mul' := fun a b ↦ smul_left_injective K hvne (by
      dsimp only
      rw [hc (a * b), mul_smul, ← hc b, ← algebraMap_smul (R := K) (A := A), ← mul_smul,
        ← Algebra.commutes, mul_smul, algebraMap_smul (R := K) (A := A), ← hc a, smul_smul,
        mul_comm])
    map_zero' := smul_left_injective K hvne (by dsimp only; rw [hc 0, zero_smul, zero_smul])
    map_add' := fun a b ↦ smul_left_injective K hvne (by
      dsimp only; rw [hc (a + b), add_smul, add_smul, hc a, hc b])
    commutes' := fun r ↦ smul_left_injective K hvne (by
      dsimp only; rw [hc (algebraMap K A r), algebraMap_smul]; rfl) }

private theorem oneDimCharacter_smul {K A S : Type*} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup S] [Module K S] [Module A S] [IsScalarTower K A S]
    (hS : Module.finrank K S = 1) (a : A) (s : S) :
    a • s = oneDimCharacter hS a • s := by
  let v := Classical.choose (finrank_eq_one_iff'.mp hS)
  have hv := Classical.choose_spec (finrank_eq_one_iff'.mp hS)
  obtain ⟨r, rfl⟩ := hv.2 s
  have ha : oneDimCharacter hS a • v = a • v := Classical.choose_spec (hv.2 (a • v))
  calc a • (r • v)
      = (a * algebraMap K A r) • v := by rw [← algebraMap_smul (R := K) (A := A), ← mul_smul]
    _ = (algebraMap K A r * a) • v := by rw [Algebra.commutes]
    _ = r • (a • v) := by rw [mul_smul, algebraMap_smul (R := K) (A := A)]
    _ = r • (oneDimCharacter hS a • v) := by rw [← ha]
    _ = oneDimCharacter hS a • (r • v) := by rw [smul_smul, smul_smul, mul_comm]

private theorem isEmpty_linearEquiv_of_oneDimCharacter_ne {k K A S₁ S₂ : Type*}
    [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
    [AddCommGroup S₁] [Module K S₁] [Module (K ⊗[k] A) S₁] [IsScalarTower K (K ⊗[k] A) S₁]
    [AddCommGroup S₂] [Module K S₂] [Module (K ⊗[k] A) S₂] [IsScalarTower K (K ⊗[k] A) S₂]
    (hS₁ : Module.finrank K S₁ = 1) (hS₂ : Module.finrank K S₂ = 1)
    (hne : ((oneDimCharacter hS₁).restrictScalars k).comp
        (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := A)) ≠
      ((oneDimCharacter hS₂).restrictScalars k).comp
        (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := A))) :
    IsEmpty (S₁ ≃ₗ[K ⊗[k] A] S₂) := by
  refine ⟨fun e ↦ hne ?_⟩
  ext a
  have hnt : Nontrivial S₁ := Module.nontrivial_of_finrank_pos (hS₁ ▸ one_pos)
  obtain ⟨v, hv⟩ := exists_ne (0 : S₁)
  have h1 : ((1 : K) ⊗ₜ[k] a) • e v =
      oneDimCharacter hS₁ ((1 : K) ⊗ₜ[k] a) • e v := by
    rw [← e.map_smul, oneDimCharacter_smul hS₁ ((1 : K) ⊗ₜ[k] a) v,
      ← algebraMap_smul (R := K) (A := K ⊗[k] A), e.map_smul,
      algebraMap_smul (R := K) (A := K ⊗[k] A)]
  have h2 : ((1 : K) ⊗ₜ[k] a) • e v = oneDimCharacter hS₂ ((1 : K) ⊗ₜ[k] a) • e v :=
    oneDimCharacter_smul hS₂ ((1 : K) ⊗ₜ[k] a) (e v)
  exact smul_left_injective K (by simpa using e.injective.ne hv) (h1.symm.trans h2)

private theorem repTrace_baseChange_tmul {k K A M : Type*}
    [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [FiniteDimensional k M]
    (c : K) (a : A) :
    Algebra.repTrace K (K ⊗[k] A) (K ⊗[k] M) (c ⊗ₜ[k] a) =
      c * algebraMap k K (Algebra.repTrace k A M a) := by
  have hca : c ⊗ₜ[k] a = c • ((1 : K) ⊗ₜ[k] a) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hca, map_smul, smul_eq_mul]
  congr 1
  rw [Algebra.repTrace_apply, Algebra.repTrace_apply]
  have hlsm : Algebra.lsmul K K (K ⊗[k] M) ((1 : K) ⊗ₜ[k] a) =
      (Algebra.lsmul k k M a).baseChange K := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro d m
    simp [TauCeti.BialgebraModule.tensorPairModule_smul_tmul]
  rw [hlsm, LinearMap.trace_baseChange]

private theorem repTrace_baseChange_eq {k K A M N : Type*}
    [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [FiniteDimensional k M]
    [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N] [FiniteDimensional k N]
    (htr : Algebra.repTrace k A M = Algebra.repTrace k A N) :
    Algebra.repTrace K (K ⊗[k] A) (K ⊗[k] M) = Algebra.repTrace K (K ⊗[k] A) (K ⊗[k] N) := by
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul c a => rw [repTrace_baseChange_tmul, repTrace_baseChange_tmul, htr]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private theorem jordanHolderMultiplicity_eq_zero_of_isSimple_of_isEmpty {B S T : Type*}
    [Ring B] [AddCommGroup S] [Module B S] [IsSimpleModule B S]
    [AddCommGroup T] [Module B T] (hne : IsEmpty (S ≃ₗ[B] T)) :
    TauCeti.jordanHolderMultiplicity B S T = 0 := by
  by_contra h0
  let s : CompositionSeries (Submodule B S) :=
    { length := 1
      toFun := fun i ↦ if i.val = 0 then ⊥ else ⊤
      step := fun i ↦ by
        fin_cases i
        change JordanHolderLattice.IsMaximal (⊥ : Submodule B S) ⊤
        exact bot_covBy_top }
  have hbot : s.head = ⊥ := rfl
  have htop : s.last = ⊤ := rfl
  obtain ⟨i, hi⟩ := (TauCeti.jordanHolderMultiplicity_ne_zero_iff s hbot htop T).mp h0
  rw [TauCeti.isCompositionFactorAt_iff] at hi
  obtain ⟨e⟩ := hi
  have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
  subst hi0
  have hcb : Submodule.comap (s.toFun (Fin.succ 0)).subtype
      (s.toFun (Fin.castSucc 0)) = ⊥ := by
    have hcast : s.toFun (Fin.castSucc 0) = ⊥ := rfl
    ext ⟨x, hx⟩
    rw [Submodule.mem_comap, Submodule.coe_subtype, hcast, Submodule.mem_bot, Submodule.mem_bot,
      Subtype.ext_iff]
    rfl
  let etop : S ≃ₗ[B] ↥(s.toFun (Fin.succ 0)) ⧸
      Submodule.comap (s.toFun (Fin.succ 0)).subtype (s.toFun (Fin.castSucc 0)) :=
    (Submodule.topEquiv (R := B) (M := S)).symm.trans
      (Submodule.quotEquivOfEqBot _ hcb).symm
  exact hne.false (etop.trans e)

private theorem upperTriangular_invariants_of_submodule_finrank_one {k K A M : Type*}
    [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [FiniteDimensional k M]
    (hM : Module.finrank k M = 2)
    (S₁ : Submodule (K ⊗[k] A) (K ⊗[k] M))
    (hS₁ : Module.finrank K S₁ = 1) :
    let χ₁ := ((oneDimCharacter hS₁).restrictScalars k).comp
      (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := A))
    let hS₂ : Module.finrank K ((K ⊗[k] M) ⧸ S₁) = 1 := by
      have hdimK : Module.finrank K (K ⊗[k] M) = 2 := by
        rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul, hM]
      have hadd := Submodule.finrank_quotient_add_finrank (S₁.restrictScalars K)
      change Module.finrank K ((K ⊗[k] M) ⧸ S₁) + Module.finrank K S₁ =
        Module.finrank K (K ⊗[k] M) at hadd
      omega
    let χ₂ := ((oneDimCharacter hS₂).restrictScalars k).comp
      (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := A))
    ∀ a : A,
      algebraMap k K (Algebra.repTrace k A M a) = χ₁ a + χ₂ a ∧
      algebraMap k K (LinearMap.det (Algebra.lsmul k k M a)) = χ₁ a * χ₂ a ∧
      (Algebra.lsmul k k M a).charpoly.map (algebraMap k K) =
        (X - C (χ₁ a)) * (X - C (χ₂ a)) := by
  intro χ₁ hS₂ χ₂ a
  have hdimK : Module.finrank K (K ⊗[k] M) = 2 := by
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul, hM]
  obtain ⟨v₁, hv₁ne, hv₁span⟩ := finrank_eq_one_iff'.mp hS₁
  let x₁ : K ⊗[k] M := v₁.val
  have hx₁ne : x₁ ≠ 0 := fun h ↦ hv₁ne (Subtype.ext h)
  have hx₁mem : x₁ ∈ S₁ := v₁.property
  have hS₁span : S₁.restrictScalars K = Submodule.span K {x₁} := by
    apply le_antisymm
    · intro z hz
      obtain ⟨c, hc⟩ := hv₁span ⟨z, hz⟩
      have hcz : c • x₁ = z := congrArg Subtype.val hc
      rw [← hcz]
      exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton x₁))
    · rw [Submodule.span_singleton_le_iff_mem]; exact hx₁mem
  have hex2 : ∃ x₂ : K ⊗[k] M, x₂ ∉ S₁ := by
    by_contra h; push Not at h
    have htop : S₁.restrictScalars K = ⊤ := eq_top_iff.mpr fun z _ ↦ h z
    have hfr := congrArg (fun S : Submodule K (K ⊗[k] M) ↦ Module.finrank K S) htop
    change Module.finrank K S₁ = Module.finrank K (⊤ : Submodule K (K ⊗[k] M)) at hfr
    rw [hS₁, finrank_top, hdimK] at hfr; omega
  obtain ⟨x₂, hx₂⟩ := hex2
  let v : Fin 2 → K ⊗[k] M := ![x₁, x₂]
  have hli : LinearIndependent K v := by
    rw [linearIndependent_fin2]
    refine ⟨fun h ↦ hx₂ (by change x₂ = 0 at h; rw [h]; exact S₁.zero_mem), fun c hc ↦ ?_⟩
    by_cases hc0 : c = 0
    · subst hc0; simp only [zero_smul, v, Matrix.cons_val_zero] at hc; exact hx₁ne hc.symm
    · apply hx₂
      have hcx : c • x₂ = x₁ := hc
      have hx₂eq : x₂ = c⁻¹ • x₁ := by rw [← hcx, inv_smul_smul₀ hc0]
      rw [hx₂eq]
      have hsm := S₁.smul_mem (algebraMap K (K ⊗[k] A) c⁻¹) hx₁mem
      rw [algebraMap_smul (R := K) (A := K ⊗[k] A)] at hsm
      exact hsm
  let b : Module.Basis (Fin 2) K (K ⊗[k] M) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdimK])
  have hb0 : b 0 = x₁ := by simp [b, v]
  have hb1 : b 1 = x₂ := by simp [b, v]
  let T_K : (K ⊗[k] M) →ₗ[K] (K ⊗[k] M) := Algebra.lsmul K K (K ⊗[k] M) ((1 : K) ⊗ₜ[k] a)
  have hT_K_x₁ : T_K x₁ = χ₁ a • x₁ :=
    congrArg Subtype.val (oneDimCharacter_smul hS₁ ((1 : K) ⊗ₜ[k] a) v₁)
  have hT_K_x₂_mem : T_K x₂ - χ₂ a • x₂ ∈ S₁ := by
    rw [← Submodule.Quotient.eq S₁]
    change S₁.mkQ (((1 : K) ⊗ₜ[k] a) • x₂) = S₁.mkQ (χ₂ a • x₂)
    have hq : S₁.mkQ (((1 : K) ⊗ₜ[k] a) • x₂) = ((1 : K) ⊗ₜ[k] a) • S₁.mkQ x₂ := rfl
    rw [hq, oneDimCharacter_smul hS₂ ((1 : K) ⊗ₜ[k] a) (S₁.mkQ x₂),
      ← algebraMap_smul (R := K) (A := K ⊗[k] A),
      ← algebraMap_smul (R := K) (A := K ⊗[k] A)]
    rfl
  have hT_K_x₂_span : T_K x₂ - χ₂ a • x₂ ∈ Submodule.span K {x₁} := by
    rw [← hS₁span]; exact hT_K_x₂_mem
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hT_K_x₂_span
  have hT_K_x₂ : T_K x₂ = r • x₁ + χ₂ a • x₂ := by rw [hr, sub_add_cancel]
  let Mat : Matrix (Fin 2) (Fin 2) K := LinearMap.toMatrix b b T_K
  have h0 : b.repr (T_K (b 0)) = χ₁ a • b.repr (b 0) := by rw [hb0, hT_K_x₁, map_smul]
  have h1 : b.repr (T_K (b 1)) = r • b.repr (b 0) + χ₂ a • b.repr (b 1) := by
    rw [hb1, hT_K_x₂, hb0, map_add, map_smul, map_smul]
  have hMat : Mat = Matrix.of ![![χ₁ a, r], ![0, χ₂ a]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Mat, LinearMap.toMatrix_apply, h0, h1, b.repr_self]
  have he : Module.Free.ChooseBasisIndex k M ≃ Fin 2 :=
    Fintype.equivFinOfCardEq
      (by rw [← Module.finrank_eq_card_basis (Module.Free.chooseBasis k M), hM])
  let bM : Module.Basis (Fin 2) k M := (Module.Free.chooseBasis k M).reindex he
  let T_k : M →ₗ[k] M := Algebra.lsmul k k M a
  have hbc : T_K = T_k.baseChange K := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro d m
    simp [T_K, T_k, TauCeti.BialgebraModule.tensorPairModule_smul_tmul]
  have hchar_k : T_k.charpoly = (LinearMap.toMatrix bM bM T_k).charpoly :=
    charpoly_eq_toMatrix_charpoly (by simp [hM]) bM T_k
  have hchar_K : T_K.charpoly = Mat.charpoly :=
    charpoly_eq_toMatrix_charpoly (by simp [hdimK]) b T_K
  have hchar_map : T_k.charpoly.map (algebraMap k K) = T_K.charpoly := by
    rw [hchar_k, ← Matrix.charpoly_map, ← LinearMap.toMatrix_baseChange K T_k bM bM, ← hbc]
    exact (charpoly_eq_toMatrix_charpoly (by simp [hdimK])
      (Algebra.TensorProduct.basis K bM) T_K).symm
  have hdet_map : algebraMap k K (LinearMap.det T_k) = LinearMap.det T_K := by
    rw [← LinearMap.det_toMatrix bM T_k, RingHom.map_det, RingHom.mapMatrix_apply,
      ← LinearMap.toMatrix_baseChange K T_k bM bM, ← hbc,
      LinearMap.det_toMatrix (Algebra.TensorProduct.basis K bM) T_K]
  have htr_map : algebraMap k K (LinearMap.trace k M T_k) = LinearMap.trace K (K ⊗[k] M) T_K := by
    rw [← LinearMap.trace_baseChange T_k K, ← hbc]
  refine ⟨?_, ?_, ?_⟩
  · rw [Algebra.repTrace_apply (k := k) (A := A) (M := M) a, htr_map,
      LinearMap.trace_eq_matrix_trace K b T_K, show LinearMap.toMatrix b b T_K = Mat from rfl,
      hMat]
    simp [Matrix.trace_fin_two]
  · rw [hdet_map, ← LinearMap.det_toMatrix b T_K, show LinearMap.toMatrix b b T_K = Mat from rfl,
      hMat]
    simp [Matrix.det_fin_two]
  · rw [hchar_map, hchar_K, hMat, Matrix.charpoly_fin_two]
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero, C_add, C_mul]
    ring

private theorem not_forall_oneDimCharacter_mem_range {k K A M : Type*}
    [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [IsSimpleModule A M] (hM : Module.finrank k M = 2)
    (S₁ : Submodule (K ⊗[k] A) (K ⊗[k] M)) (hS₁ : Module.finrank K S₁ = 1) :
    ¬ ∀ a : A, (oneDimCharacter hS₁) ((1 : K) ⊗ₜ[k] a) ∈ Set.range (algebraMap k K) := by
  intro hall
  let χ₀fun : A → k := fun a ↦ Classical.choose (hall a)
  have hχ₀ : ∀ a : A, algebraMap k K (χ₀fun a) = oneDimCharacter hS₁ ((1 : K) ⊗ₜ[k] a) :=
    fun a ↦ Classical.choose_spec (hall a)
  have hinj : Function.Injective (algebraMap k K) := RingHom.injective (algebraMap k K)
  let χ : A →ₐ[k] K :=
    ((oneDimCharacter hS₁).restrictScalars k).comp
      (Algebra.TensorProduct.includeRight (R := k) (A := K) (B := A))
  have hχ : ∀ a : A, χ a = oneDimCharacter hS₁ ((1 : K) ⊗ₜ[k] a) := fun _ ↦ rfl
  let χ₀ : A →ₐ[k] k :=
    { toFun := χ₀fun
      map_one' := hinj (by rw [hχ₀, map_one, show ((1 : K) ⊗ₜ[k] (1 : A)) = 1 from rfl,
        map_one])
      map_mul' := fun a b ↦ hinj (by
        rw [map_mul, hχ₀, hχ₀, hχ₀, ← map_mul]; congr 1
        simp [Algebra.TensorProduct.tmul_mul_tmul])
      map_zero' := hinj (by rw [map_zero, hχ₀, TensorProduct.tmul_zero, map_zero])
      map_add' := fun a b ↦ hinj (by
        rw [map_add, hχ₀, hχ₀, hχ₀, TensorProduct.tmul_add, map_add])
      commutes' := fun r ↦ hinj (by
        rw [hχ₀, ← hχ, AlgHom.commutes]; rfl) }
  have : FiniteDimensional k M := Module.finite_of_finrank_pos (by rw [hM]; norm_num)
  have hS₁nt : Nontrivial S₁ := Module.nontrivial_of_finrank_pos (hS₁ ▸ one_pos)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : S₁)
  let M₀ := Algebra.TwistModule χ₀ k
  let e₀ : k ≃ₗ[k] M₀ := Algebra.TwistModule.of χ₀ k
  have hM₀_dim : Module.finrank k M₀ = 1 := by rw [← LinearEquiv.finrank_eq e₀, Module.finrank_self]
  have hM₀_simple : IsSimpleModule A M₀ := isSimpleModule_of_finrank_eq_one hM₀_dim
  let fBil : K →ₗ[k] M₀ →ₗ[k] (K ⊗[k] M) :=
    { toFun := fun d ↦
        { toFun := fun r ↦ (d * algebraMap k K (e₀.symm r)) • v₀.val
          map_add' := fun x y ↦ by rw [map_add, map_add, mul_add, add_smul]
          map_smul' := fun c x ↦ by
            rw [RingHom.id_apply, map_smul, smul_eq_mul, map_mul, ← mul_assoc,
              mul_comm d (algebraMap k K c), mul_assoc, ← smul_smul,
              ← algebraMap_smul (R := k) (A := K)] }
      map_add' := fun d₁ d₂ ↦ LinearMap.ext fun r ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, add_mul, add_smul]
      map_smul' := fun c d ↦ LinearMap.ext fun r ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def, mul_assoc, ← smul_smul,
          ← algebraMap_smul (R := k) (A := K)] }
  let ΦK : (K ⊗[k] M₀) →ₗ[k] (K ⊗[k] M) := TensorProduct.lift fBil
  have hΦK_tmul : ∀ (d : K) (r : M₀), ΦK (d ⊗ₜ[k] r) = (d * algebraMap k K (e₀.symm r)) • v₀.val :=
    fun _ _ ↦ rfl
  let Φ : (K ⊗[k] M₀) →ₗ[K ⊗[k] A] (K ⊗[k] M) :=
    { toFun := ΦK
      map_add' := ΦK.map_add
      map_smul' := fun x z ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul c a =>
          induction z using TensorProduct.inductionOn with
          | tmul d r =>
            rw [TauCeti.BialgebraModule.tensorPairModule_smul_tmul, hΦK_tmul, hΦK_tmul]
            have ha_r : e₀.symm (a • r) = χ₀ a * e₀.symm r := by
              have h1 := Algebra.TwistModule.smul_of χ₀ k a (e₀.symm r)
              rw [LinearEquiv.apply_symm_apply] at h1
              rw [h1, LinearEquiv.symm_apply_apply, smul_eq_mul]
            rw [ha_r, map_mul]
            have hχ₀a : algebraMap k K (χ₀ a) = oneDimCharacter hS₁ ((1 : K) ⊗ₜ[k] a) := hχ₀ a
            rw [hχ₀a, RingHom.id_apply]
            have hact : (c ⊗ₜ[k] a) • v₀.val =
                (c * oneDimCharacter hS₁ ((1 : K) ⊗ₜ[k] a)) • v₀.val := by
              have hca : c ⊗ₜ[k] a = c • ((1 : K) ⊗ₜ[k] a) := by
                rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
              have h1 := congrArg Subtype.val (oneDimCharacter_smul hS₁ ((1 : K) ⊗ₜ[k] a) v₀)
              change ((1 : K) ⊗ₜ[k] a) • v₀.val =
                oneDimCharacter hS₁ ((1 : K) ⊗ₜ[k] a) • v₀.val at h1
              rw [hca, smul_assoc, h1, smul_smul]
            symm
            rw [← algebraMap_smul (R := K) (A := K ⊗[k] A), ← mul_smul, ← Algebra.commutes,
              mul_smul, algebraMap_smul (R := K) (A := K ⊗[k] A), hact, smul_smul]
            congr 1; simp only [smul_eq_mul]; ring
          | add z₁ z₂ hz₁ hz₂ => simp only [smul_add, map_add, hz₁, hz₂]
        | add x₁ x₂ hx₁ hx₂ => simp only [add_smul, map_add, hx₁, hx₂] }
  have hΦne : Φ ≠ 0 := by
    intro h0
    have h1 := LinearMap.congr_fun h0 ((1 : K) ⊗ₜ[k] e₀ 1)
    change ΦK ((1 : K) ⊗ₜ[k] e₀ 1) = 0 at h1
    rw [hΦK_tmul, LinearEquiv.symm_apply_apply, map_one, mul_one, one_smul] at h1
    exact hv₀ (Subtype.ext h1)
  obtain ⟨φ, hφ⟩ := exists_nonzero_linearMap_of_baseChange (k := k) (K := K) (A := A)
    (M := M₀) (N := M) ⟨Φ, hΦne⟩
  obtain ⟨e⟩ := linearEquiv_of_nonzero_linearMap_of_isSimple hφ
  have hdim_eq : Module.finrank k M₀ = Module.finrank k M :=
    LinearEquiv.finrank_eq (e.restrictScalars k)
  rw [hM₀_dim, hM] at hdim_eq
  omega

private theorem pow_prime_ne_self_of_not_mem_range {p : ℕ} [Fact p.Prime]
    {α : AlgebraicClosure (ZMod p)}
    (hα : α ∉ Set.range (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))) :
    α ^ p ≠ α := by
  classical
  intro heq; apply hα
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  let Kbar := AlgebraicClosure (ZMod p)
  let P : Polynomial Kbar := X ^ p - X
  have hd : P.natDegree = p := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hp]
  have hPne : P ≠ 0 := by
    intro h0; have hdeg := congrArg Polynomial.natDegree h0
    rw [hd, Polynomial.natDegree_zero] at hdeg; omega
  let s : Finset Kbar := Finset.univ.image (algebraMap (ZMod p) Kbar)
  have hsub : s.val ≤ P.roots := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ s
    · rw [Multiset.count_eq_one_of_mem s.nodup (Finset.mem_val.mpr hx)]
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hx
      exact Multiset.count_pos.mpr (by
        rw [Polynomial.mem_roots hPne, IsRoot.def, eval_sub, eval_pow, eval_X,
          ← map_pow, ZMod.pow_card, sub_self])
    · rw [Multiset.count_eq_zero.mpr (by simpa using hx)]; exact Nat.zero_le _
  have hcard_le : P.roots.card ≤ p := (Polynomial.card_roots' P).trans_eq hd
  have hscard : s.card = p := by
    rw [Finset.card_image_of_injective _ (RingHom.injective _), Finset.card_univ, ZMod.card]
  have heqs : s.val = P.roots :=
    Multiset.eq_of_le_of_card_le hsub (by simpa [hscard] using hcard_le)
  have hαroot : α ∈ P.roots := by
    rw [Polynomial.mem_roots hPne, IsRoot.def, eval_sub, eval_pow, eval_X, heq, sub_self]
  rw [← heqs, Finset.mem_val] at hαroot
  obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hαroot
  exact ⟨c, hc⟩

private noncomputable def frobAlgEquiv (p : ℕ) [Fact p.Prime] :
    AlgebraicClosure (ZMod p) ≃ₐ[ZMod p] AlgebraicClosure (ZMod p) :=
  AlgEquiv.ofBijective
    { toRingHom := frobenius (AlgebraicClosure (ZMod p)) p
      commutes' := fun r ↦ by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_ofClass, frobenius_def, ← map_pow, ZMod.pow_card] }
    ⟨(frobenius (AlgebraicClosure (ZMod p)) p).injective, fun y ↦ by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq y (Fact.out : p.Prime).pos
      exact ⟨z, hz⟩⟩

private theorem frobenius_twist_split_of_finrank_two {p : ℕ} [Fact p.Prime] {A X : Type*}
    [Ring A] [Algebra (ZMod p) A] [AddCommGroup X] [Module (ZMod p) X] [Module A X]
    [IsScalarTower (ZMod p) A X] (hX : Module.finrank (ZMod p) X = 2)
    (T₁ : Submodule (AlgebraicClosure (ZMod p) ⊗[ZMod p] A)
      (AlgebraicClosure (ZMod p) ⊗[ZMod p] X))
    (hT₁ : Module.finrank (AlgebraicClosure (ZMod p)) T₁ = 1)
    {a₀ : A}
    (ha₀ : oneDimCharacter hT₁ ((1 : AlgebraicClosure (ZMod p)) ⊗ₜ[ZMod p] a₀) ∉
      Set.range (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))) :
    ∃ T₁' : Submodule (AlgebraicClosure (ZMod p) ⊗[ZMod p] A)
        (AlgebraicClosure (ZMod p) ⊗[ZMod p] X),
      Module.finrank (AlgebraicClosure (ZMod p)) T₁' = 1 ∧
      IsEmpty (T₁ ≃ₗ[AlgebraicClosure (ZMod p) ⊗[ZMod p] A] T₁') ∧
      Nonempty ((AlgebraicClosure (ZMod p) ⊗[ZMod p] X) ≃ₗ[AlgebraicClosure (ZMod p) ⊗[ZMod p] A]
        (T₁ × T₁')) ∧
      Nonempty (((AlgebraicClosure (ZMod p) ⊗[ZMod p] X) ⧸ T₁') ≃ₗ[
        AlgebraicClosure (ZMod p) ⊗[ZMod p] A] T₁) := by
  let k := ZMod p
  let Kbar := AlgebraicClosure k
  let AK := Kbar ⊗[k] A
  let XK := Kbar ⊗[k] X
  let γ : Kbar ≃ₐ[k] Kbar := frobAlgEquiv p
  let Φγ : XK ≃ₗ[k] XK := LinearEquiv.rTensor X γ.toLinearEquiv
  have hΦγ_smul : ∀ (c : Kbar) (z : XK), Φγ (c • z) = γ c • Φγ z := by
    intro c z
    induction z using TensorProduct.inductionOn with
    | tmul d x => change (γ (c * d)) ⊗ₜ[k] x = (γ c * γ d) ⊗ₜ[k] x; rw [map_mul]
    | add z₁ z₂ hz₁ hz₂ => rw [smul_add, map_add, hz₁, hz₂, map_add, smul_add]
  have hΦγ_act : ∀ (a : A) (z : XK),
      Φγ (((1 : Kbar) ⊗ₜ[k] a) • z) = ((1 : Kbar) ⊗ₜ[k] a) • Φγ z := by
    intro a z
    induction z using TensorProduct.inductionOn with
    | tmul d x =>
      rw [TauCeti.BialgebraModule.tensorPairModule_smul_tmul, LinearEquiv.rTensor_tmul,
        LinearEquiv.rTensor_tmul, TauCeti.BialgebraModule.tensorPairModule_smul_tmul]
      simp
    | add z₁ z₂ hz₁ hz₂ => rw [smul_add, map_add, hz₁, hz₂, map_add, smul_add]
  have hΦγ_symm_smul : ∀ (c : Kbar) (z : XK), Φγ.symm (c • z) = γ.symm c • Φγ.symm z := by
    intro c z; apply Φγ.injective
    rw [LinearEquiv.apply_symm_apply, hΦγ_smul, LinearEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply]
  have hΦγ_symm_act : ∀ (a : A) (z : XK),
      Φγ.symm (((1 : Kbar) ⊗ₜ[k] a) • z) = ((1 : Kbar) ⊗ₜ[k] a) • Φγ.symm z := by
    intro a z; apply Φγ.injective
    rw [LinearEquiv.apply_symm_apply, hΦγ_act, LinearEquiv.apply_symm_apply]
  let T₁' : Submodule AK XK :=
    { carrier := { z : XK | Φγ.symm z ∈ T₁ }
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ by
        change Φγ.symm (x + y) ∈ T₁; rw [map_add]; exact T₁.add_mem hx hy
      smul_mem' := fun x z hz ↦ by
        change Φγ.symm (x • z) ∈ T₁
        induction x using TensorProduct.inductionOn with
        | tmul c a =>
          have hca : c ⊗ₜ[k] a = c • ((1 : Kbar) ⊗ₜ[k] a) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [hca, smul_assoc, hΦγ_symm_smul, hΦγ_symm_act, ← smul_assoc]
          have hca2 : (γ.symm c) • ((1 : Kbar) ⊗ₜ[k] a) = (γ.symm c) ⊗ₜ[k] a := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [hca2]
          exact T₁.smul_mem _ hz
        | add x₁ x₂ hx₁ hx₂ => rw [add_smul, map_add]; exact T₁.add_mem hx₁ hx₂ }
  obtain ⟨v₁, hv₁ne, hv₁span⟩ := finrank_eq_one_iff'.mp hT₁
  let w₁ : T₁' := ⟨Φγ v₁.val, by change Φγ.symm (Φγ v₁.val) ∈ T₁; simp⟩
  have hw₁ne : w₁ ≠ 0 := fun h ↦
    hv₁ne (Subtype.ext (Φγ.injective (by simpa [w₁] using congrArg Subtype.val h)))
  have hT₁' : Module.finrank Kbar T₁' = 1 := by
    refine finrank_eq_one_iff'.mpr ⟨w₁, hw₁ne, fun z ↦ ?_⟩
    obtain ⟨c, hc⟩ := hv₁span ⟨Φγ.symm z.val, z.property⟩
    refine ⟨γ c, Subtype.ext ?_⟩
    have hc1 : c • v₁.val = Φγ.symm z.val := congrArg Subtype.val hc
    have hc2 := congrArg Φγ hc1
    rw [hΦγ_smul, LinearEquiv.apply_symm_apply] at hc2
    exact hc2
  let β := oneDimCharacter hT₁ ((1 : Kbar) ⊗ₜ[k] a₀)
  have hβ_ne : β ^ p ≠ β := pow_prime_ne_self_of_not_mem_range ha₀
  have hact_w₁ : ((1 : Kbar) ⊗ₜ[k] a₀) • w₁.val = (β ^ p) • w₁.val := by
    have h1 := congrArg Subtype.val (oneDimCharacter_smul hT₁ ((1 : Kbar) ⊗ₜ[k] a₀) v₁)
    change ((1 : Kbar) ⊗ₜ[k] a₀) • v₁.val = β • v₁.val at h1
    change ((1 : Kbar) ⊗ₜ[k] a₀) • Φγ v₁.val = (β ^ p) • Φγ v₁.val
    rw [← hΦγ_act, h1, hΦγ_smul]
    rfl
  have hT₁'_char : oneDimCharacter hT₁' ((1 : Kbar) ⊗ₜ[k] a₀) = β ^ p := by
    have h1 := congrArg Subtype.val (oneDimCharacter_smul hT₁' ((1 : Kbar) ⊗ₜ[k] a₀) w₁)
    change ((1 : Kbar) ⊗ₜ[k] a₀) • w₁.val =
        oneDimCharacter hT₁' ((1 : Kbar) ⊗ₜ[k] a₀) • w₁.val at h1
    rw [hact_w₁] at h1
    exact (smul_left_injective Kbar (fun h ↦ hw₁ne (Subtype.ext h)) h1).symm
  have hnoniso : IsEmpty (T₁ ≃ₗ[AK] T₁') := by
    refine isEmpty_linearEquiv_of_oneDimCharacter_ne hT₁ hT₁' ?_
    intro heq
    have h := AlgHom.congr_fun heq a₀
    change β = oneDimCharacter hT₁' ((1 : Kbar) ⊗ₜ[k] a₀) at h
    rw [hT₁'_char] at h
    exact hβ_ne h.symm
  have hdisj : Disjoint T₁ T₁' := by
    rw [disjoint_iff, eq_bot_iff]
    intro z hz
    rw [Submodule.mem_inf] at hz
    have h1 := congrArg Subtype.val (oneDimCharacter_smul hT₁ ((1 : Kbar) ⊗ₜ[k] a₀) ⟨z, hz.1⟩)
    have h2 := congrArg Subtype.val (oneDimCharacter_smul hT₁' ((1 : Kbar) ⊗ₜ[k] a₀) ⟨z, hz.2⟩)
    change ((1 : Kbar) ⊗ₜ[k] a₀) • z = β • z at h1
    change ((1 : Kbar) ⊗ₜ[k] a₀) • z = oneDimCharacter hT₁' ((1 : Kbar) ⊗ₜ[k] a₀) • z at h2
    rw [hT₁'_char] at h2
    have hsub : (β ^ p - β) • z = 0 := by rw [sub_smul, ← h2, ← h1, sub_self]
    rcases smul_eq_zero.mp hsub with hc | hz0
    · exact (hβ_ne (sub_eq_zero.mp hc)).elim
    · rw [Submodule.mem_bot]; exact hz0
  have : FiniteDimensional k X := Module.finite_of_finrank_pos (by rw [hX]; norm_num)
  have hdimXK : Module.finrank Kbar XK = 2 := by
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul, hX]
  have hsup : T₁ ⊔ T₁' = ⊤ := by
    have hle := Submodule.finrank_sup_add_finrank_inf_eq
      (T₁.restrictScalars Kbar) (T₁'.restrictScalars Kbar)
    have hinf_bot : T₁.restrictScalars Kbar ⊓ T₁'.restrictScalars Kbar = ⊥ := by
      rw [eq_bot_iff]; intro z hz
      exact (disjoint_iff.mp hdisj ▸ hz : z ∈ (⊥ : Submodule AK XK))
    have hinf0 : Module.finrank Kbar (↥(T₁.restrictScalars Kbar ⊓ T₁'.restrictScalars Kbar)) =
        0 := by
      rw [hinf_bot, finrank_bot]
    have hT₁r : Module.finrank Kbar ↥(T₁.restrictScalars Kbar) = 1 := hT₁
    have hT₁'r : Module.finrank Kbar ↥(T₁'.restrictScalars Kbar) = 1 := hT₁'
    have hsup_fr : Module.finrank Kbar (↥(T₁.restrictScalars Kbar ⊔ T₁'.restrictScalars Kbar)) =
        2 := by
      rw [hinf0, hT₁r, hT₁'r] at hle
      omega
    have htopK : T₁.restrictScalars Kbar ⊔ T₁'.restrictScalars Kbar = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hsup_fr.trans hdimXK.symm)
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ T₁.restrictScalars Kbar ⊔ T₁'.restrictScalars Kbar := htopK ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
    exact Submodule.add_mem _ (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hy)
  have hcodisj : Codisjoint T₁ T₁' := codisjoint_iff.mpr hsup
  have hcodisj' : Codisjoint T₁' T₁ :=
    codisjoint_iff.mpr ((@sup_comm (Submodule AK XK) _ T₁' T₁).trans hsup)
  exact ⟨T₁', hT₁', hnoniso, ⟨(Submodule.prodEquivOfIsCompl T₁ T₁' ⟨hdisj, hcodisj⟩).symm⟩,
    ⟨Submodule.quotientEquivOfIsCompl T₁' T₁ ⟨hdisj.symm, hcodisj'⟩⟩⟩

private theorem exists_submodule_finrank_one_of_not_isSimple {K B V : Type*} [Field K] [Ring B]
    [Algebra K B] [AddCommGroup V] [Module K V] [Module B V] [IsScalarTower K B V]
    (hV : Module.finrank K V = 2) (hnot : ¬ IsSimpleModule B V) :
    ∃ T₁ : Submodule B V, Module.finrank K T₁ = 1 ∧ Module.finrank K (V ⧸ T₁) = 1 := by
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hV]; norm_num)
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by rw [hV]; norm_num)
  have hnotsimp : ¬ IsSimpleOrder (Submodule B V) := by
    simpa [isSimpleModule_iff] using hnot
  obtain ⟨T₁, hne_bot, hne_top⟩ : ∃ T₁ : Submodule B V, T₁ ≠ ⊥ ∧ T₁ ≠ ⊤ := by
    rw [isSimpleOrder_iff] at hnotsimp
    push Not at hnotsimp
    obtain ⟨T₁, h⟩ := hnotsimp inferInstance
    exact ⟨T₁, h.1, h.2⟩
  have hpos : 0 < Module.finrank K T₁ := by
    by_contra h0
    have h0' : Module.finrank K ↥(T₁.restrictScalars K) = 0 := by
      change Module.finrank K ↥T₁ = 0; omega
    have hbot : T₁.restrictScalars K = ⊥ := Submodule.finrank_eq_zero.mp h0'
    exact hne_bot (SetLike.ext fun x ↦ by
      change x ∈ T₁.restrictScalars K ↔ x ∈ (⊥ : Submodule B V)
      rw [hbot]; rfl)
  have hlt : Module.finrank K T₁ < 2 := by
    by_contra hge
    have hle : Module.finrank K T₁ ≤ 2 := hV ▸ Submodule.finrank_le (T₁.restrictScalars K)
    have htop : T₁.restrictScalars K = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by omega : Module.finrank K T₁ = Module.finrank K V)
    exact hne_top (SetLike.ext fun x ↦ by
      change x ∈ T₁.restrictScalars K ↔ x ∈ (⊤ : Submodule B V)
      rw [htop]; rfl)
  have hT₁ : Module.finrank K T₁ = 1 := by omega
  have hT₂ : Module.finrank K (V ⧸ T₁) = 1 := by
    have hadd := Submodule.finrank_quotient_add_finrank (T₁.restrictScalars K)
    change Module.finrank K (V ⧸ T₁) + Module.finrank K T₁ = Module.finrank K V at hadd
    rw [hT₁, hV] at hadd
    omega
  exact ⟨T₁, hT₁, hT₂⟩

private theorem nonempty_linearEquiv_of_jordanHolderMultiplicity_ne_zero {B S T : Type*}
    [Ring B] [AddCommGroup S] [Module B S] [IsSimpleModule B S]
    [AddCommGroup T] [Module B T]
    (h : TauCeti.jordanHolderMultiplicity B S T ≠ 0) : Nonempty (S ≃ₗ[B] T) := by
  by_contra hno
  rw [not_nonempty_iff] at hno
  exact h (jordanHolderMultiplicity_eq_zero_of_isSimple_of_isEmpty hno)

private theorem oneDimCharacter_tmul_eq_of_linearEquiv {k K A S T : Type*}
    [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
    [AddCommGroup S] [Module K S] [Module (K ⊗[k] A) S] [IsScalarTower K (K ⊗[k] A) S]
    [AddCommGroup T] [Module K T] [Module (K ⊗[k] A) T] [IsScalarTower K (K ⊗[k] A) T]
    (hS : Module.finrank K S = 1) (hT : Module.finrank K T = 1)
    (e : S ≃ₗ[K ⊗[k] A] T) (a : A) :
    oneDimCharacter hS ((1 : K) ⊗ₜ[k] a) = oneDimCharacter hT ((1 : K) ⊗ₜ[k] a) := by
  have hnt : Nontrivial S := Module.nontrivial_of_finrank_pos (hS ▸ one_pos)
  obtain ⟨v, hv⟩ := exists_ne (0 : S)
  have h1 : ((1 : K) ⊗ₜ[k] a) • e v = oneDimCharacter hS ((1 : K) ⊗ₜ[k] a) • e v := by
    rw [← e.map_smul, oneDimCharacter_smul hS ((1 : K) ⊗ₜ[k] a) v,
      ← algebraMap_smul (R := K) (A := K ⊗[k] A), e.map_smul,
      algebraMap_smul (R := K) (A := K ⊗[k] A)]
  have h2 : ((1 : K) ⊗ₜ[k] a) • e v = oneDimCharacter hT ((1 : K) ⊗ₜ[k] a) • e v :=
    oneDimCharacter_smul hT ((1 : K) ⊗ₜ[k] a) (e v)
  exact smul_left_injective K (by simpa using e.injective.ne hv) (h1.symm.trans h2)

private theorem nonempty_linearEquiv_of_repTrace_eq_of_isSimple_finrank_two_core
    {p : ℕ} [Fact p.Prime] {A : Type v} {M N : Type w} [Ring A] [Algebra (ZMod p) A]
    [AddCommGroup M] [Module (ZMod p) M] [Module A M] [IsScalarTower (ZMod p) A M]
    [IsSimpleModule A M] (hM : Module.finrank (ZMod p) M = 2)
    [AddCommGroup N] [Module (ZMod p) N] [Module A N] [IsScalarTower (ZMod p) A N]
    (hN : Module.finrank (ZMod p) N = 2)
    (htr : Algebra.repTrace (ZMod p) A M = Algebra.repTrace (ZMod p) A N) :
    IsSimpleModule A N ∧ Nonempty (M ≃ₗ[A] N) := by
  let k := ZMod p
  let Kbar := AlgebraicClosure k
  let AK := Kbar ⊗[k] A
  let MK := Kbar ⊗[k] M
  let NK := Kbar ⊗[k] N
  have : FiniteDimensional k M := Module.finite_of_finrank_pos (by rw [hM]; norm_num)
  have : FiniteDimensional k N := Module.finite_of_finrank_pos (by rw [hN]; norm_num)
  have : IsNoetherian AK MK := isNoetherian_of_tower Kbar inferInstance
  have : IsArtinian AK MK := isArtinian_of_tower Kbar inferInstance
  have : IsNoetherian AK NK := isNoetherian_of_tower Kbar inferInstance
  have : IsArtinian AK NK := isArtinian_of_tower Kbar inferInstance
  have hdimMK : Module.finrank Kbar MK = 2 := by
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul, hM]
  have hdimNK : Module.finrank Kbar NK = 2 := by
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul, hN]
  have htrK : Algebra.repTrace Kbar AK MK = Algebra.repTrace Kbar AK NK :=
    repTrace_baseChange_eq htr
  have hmod : ∀ (S : Type (max v w)) [AddCommGroup S] [Module AK S] [IsSimpleModule AK S],
      TauCeti.jordanHolderMultiplicity AK MK S ≡
        TauCeti.jordanHolderMultiplicity AK NK S [MOD p] :=
    (Algebra.repTrace_eq_iff_jordanHolderMultiplicity_modEq p).mp htrK
  have hstep : IsSimpleModule A N → Nonempty (MK ≃ₗ[AK] NK) →
      IsSimpleModule A N ∧ Nonempty (M ≃ₗ[A] N) := by
    intro hNsimple ⟨eK⟩
    have hne : (eK : MK →ₗ[AK] NK) ≠ 0 := by
      intro h0
      have hnt : Nontrivial MK := Module.nontrivial_of_finrank_pos (by rw [hdimMK]; norm_num)
      obtain ⟨z, hz⟩ := exists_ne (0 : MK)
      exact hz (eK.injective (by simpa using LinearMap.congr_fun h0 z))
    obtain ⟨φ, hφ⟩ := exists_nonzero_linearMap_of_baseChange (k := k) (K := Kbar) (A := A)
      (M := M) (N := N) ⟨eK.toLinearMap, hne⟩
    exact ⟨hNsimple, linearEquiv_of_nonzero_linearMap_of_isSimple hφ⟩
  by_cases hMK_simple : IsSimpleModule AK MK
  · have : IsSimpleModule AK (ULift.{v} MK) :=
      (ULift.moduleEquiv (R := AK) (M := MK)).symm.isSimpleModule_iff.mp hMK_simple
    have hmultM : TauCeti.jordanHolderMultiplicity AK MK (ULift.{v} MK) = 1 :=
      TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv
        (ULift.{v} MK) (ULift.moduleEquiv (R := AK) (M := MK)).symm
    have hmultN_mod : 1 ≡ TauCeti.jordanHolderMultiplicity AK NK (ULift.{v} MK) [MOD p] := by
      simpa [hmultM] using hmod (ULift.{v} MK)
    have hmultN_ne : TauCeti.jordanHolderMultiplicity AK NK (ULift.{v} MK) ≠ 0 := by
      intro h0; rw [h0, Nat.ModEq] at hmultN_mod
      have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
      rw [Nat.mod_eq_of_lt hp1, Nat.zero_mod] at hmultN_mod; omega
    obtain ⟨s, hs_bot, hs_top⟩ := exists_compositionSeries_of_isNoetherian_isArtinian AK NK
    obtain ⟨i, hi⟩ := (TauCeti.jordanHolderMultiplicity_ne_zero_iff s hs_bot hs_top
      (ULift.{v} MK)).mp hmultN_ne
    rw [TauCeti.isCompositionFactorAt_iff] at hi
    obtain ⟨ei⟩ := hi
    let eSub : (↥(s.toFun i.succ) ⧸
        Submodule.comap (s.toFun i.succ).subtype (s.toFun i.castSucc)) ≃ₗ[AK] MK :=
      ei.trans ULift.moduleEquiv
    have hsub_dim : Module.finrank Kbar (↥(s.toFun i.succ) ⧸
        Submodule.comap (s.toFun i.succ).subtype (s.toFun i.castSucc)) = 2 := by
      rw [LinearEquiv.finrank_eq (eSub.restrictScalars Kbar), hdimMK]
    have : FiniteDimensional Kbar ↥(s.toFun i.succ) :=
      Module.Finite.of_injective ((s.toFun i.succ).subtype.restrictScalars Kbar)
        Subtype.val_injective
    have hadd := Submodule.finrank_quotient_add_finrank
      ((Submodule.comap (s.toFun i.succ).subtype (s.toFun i.castSucc)).restrictScalars Kbar)
    change Module.finrank Kbar (↥(s.toFun i.succ) ⧸
        Submodule.comap (s.toFun i.succ).subtype (s.toFun i.castSucc)) +
      Module.finrank Kbar ↥(Submodule.comap (s.toFun i.succ).subtype (s.toFun i.castSucc)) =
      Module.finrank Kbar ↥(s.toFun i.succ) at hadd
    have hle_top : Module.finrank Kbar (↥(s.toFun i.succ)) ≤ 2 :=
      hdimNK ▸ Submodule.finrank_le ((s.toFun i.succ).restrictScalars Kbar)
    have hsucc_dim : Module.finrank Kbar (↥(s.toFun i.succ)) = 2 := by omega
    have hbot_dim : Module.finrank Kbar
        (↥(Submodule.comap (s.toFun i.succ).subtype (s.toFun i.castSucc))) = 0 := by omega
    have hsucc_top : s.toFun i.succ = ⊤ := by
      have hK : (s.toFun i.succ).restrictScalars Kbar = ⊤ :=
        Submodule.eq_top_of_finrank_eq (hsucc_dim.trans hdimNK.symm)
      exact SetLike.ext fun z ↦ by
        change z ∈ (s.toFun i.succ).restrictScalars Kbar ↔ z ∈ (⊤ : Submodule AK NK)
        rw [hK]; rfl
    have hcomap_bot : Submodule.comap (s.toFun i.succ).subtype (s.toFun i.castSucc) = ⊥ := by
      have : FiniteDimensional Kbar
          ↥(Submodule.comap (s.toFun i.succ).subtype (s.toFun i.castSucc)) :=
        Module.Finite.of_injective
          ((Submodule.comap (s.toFun i.succ).subtype (s.toFun i.castSucc)).subtype.restrictScalars
            Kbar) Subtype.val_injective
      have hK : (Submodule.comap (s.toFun i.succ).subtype
          (s.toFun i.castSucc)).restrictScalars Kbar = ⊥ :=
        Submodule.finrank_eq_zero.mp hbot_dim
      exact SetLike.ext fun z ↦ by
        change z ∈ (Submodule.comap (s.toFun i.succ).subtype
          (s.toFun i.castSucc)).restrictScalars Kbar ↔ z ∈ _
        rw [hK]; rfl
    let eNK_MK : NK ≃ₗ[AK] MK :=
      ((Submodule.quotEquivOfEqBot _ hcomap_bot).trans
        ((LinearEquiv.ofEq _ _ hsucc_top).trans
          (Submodule.topEquiv (R := AK) (M := NK)))).symm.trans eSub
    have hNK_simple : IsSimpleModule AK NK := (eNK_MK.isSimpleModule_iff).mpr hMK_simple
    have hN_simple : IsSimpleModule A N := by
      rw [isSimpleModule_iff, isSimpleOrder_iff]
      have : Nontrivial N := Module.nontrivial_of_finrank_pos (by rw [hN]; norm_num)
      refine ⟨inferInstance, fun L ↦ ?_⟩
      let incL : (Kbar ⊗[k] L) →ₗ[AK] NK :=
        TauCeti.BialgebraModule.tensorPairMap k (LinearMap.id : Kbar →ₗ[Kbar] Kbar) L.subtype
      have hincL_inj : Function.Injective incL := by
        have heq : (incL.restrictScalars k : (Kbar ⊗[k] L) →ₗ[k] NK) =
            (L.subtype.restrictScalars k).lTensor Kbar := by
          apply LinearMap.ext
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul c x =>
            rw [LinearMap.coe_restrictScalars, TauCeti.BialgebraModule.tensorPairMap_tmul,
              LinearMap.lTensor_tmul]
            rfl
          | add x y hx hy =>
            simp only [LinearMap.coe_restrictScalars, map_add] at hx hy ⊢
            rw [hx, hy]
        change Function.Injective (incL.restrictScalars k)
        rw [heq]
        exact Module.Flat.lTensor_preserves_injective_linearMap
          (L.subtype.restrictScalars k) Subtype.val_injective
      let LK : Submodule AK NK := LinearMap.range incL
      have hLK_dim : Module.finrank Kbar LK = Module.finrank k L := by
        have heq := LinearEquiv.finrank_eq
          ((LinearEquiv.ofInjective incL hincL_inj).restrictScalars Kbar)
        rw [← heq, Module.finrank_tensorProduct, Module.finrank_self, one_mul]
      rcases eq_bot_or_eq_top LK with hLK | hLK
      · left
        have : Subsingleton LK := by rw [hLK]; infer_instance
        have hdim0 : Module.finrank k L = 0 := by
          rw [← hLK_dim, Module.finrank_zero_of_subsingleton]
        have hK : L.restrictScalars k = ⊥ := Submodule.finrank_eq_zero.mp hdim0
        exact SetLike.ext fun x ↦ by
          change x ∈ L.restrictScalars k ↔ x ∈ (⊥ : Submodule A N); rw [hK]; rfl
      · right
        have hLKK : LK.restrictScalars Kbar = ⊤ := SetLike.ext fun z ↦ by
          change z ∈ LK ↔ z ∈ (⊤ : Submodule AK NK); rw [hLK]
        have hdim2 : Module.finrank k L = 2 := by
          change Module.finrank Kbar (LK.restrictScalars Kbar) = Module.finrank k L at hLK_dim
          rw [← hLK_dim, hLKK, finrank_top, hdimNK]
        have hK : L.restrictScalars k = ⊤ :=
          Submodule.eq_top_of_finrank_eq (hdim2.trans hN.symm)
        exact SetLike.ext fun x ↦ by
          change x ∈ L.restrictScalars k ↔ x ∈ (⊤ : Submodule A N)
          rw [hK]; rfl
    exact hstep hN_simple ⟨eNK_MK.symm⟩
  · obtain ⟨S₁, hS₁_dim, hS₂_dim⟩ :=
      exists_submodule_finrank_one_of_not_isSimple hdimMK hMK_simple
    let S₂ := MK ⧸ S₁
    have hS₁_simple : IsSimpleModule AK S₁ := isSimpleModule_of_finrank_eq_one hS₁_dim
    have hS₂_simple : IsSimpleModule AK S₂ := isSimpleModule_of_finrank_eq_one hS₂_dim
    let χ₁ := ((oneDimCharacter hS₁_dim).restrictScalars k).comp
      (Algebra.TensorProduct.includeRight (R := k) (A := Kbar) (B := A))
    let χ₂ := ((oneDimCharacter hS₂_dim).restrictScalars k).comp
      (Algebra.TensorProduct.includeRight (R := k) (A := Kbar) (B := A))
    have hinv := upperTriangular_invariants_of_submodule_finrank_one hM S₁ hS₁_dim
    have hχ_ne : χ₁ ≠ χ₂ := by
      intro heq
      apply not_forall_oneDimCharacter_mem_range hM S₁ hS₁_dim
      intro a
      obtain ⟨htr_a, hdet_a, _⟩ := hinv a
      have ha1 : χ₁ a = χ₂ a := AlgHom.congr_fun heq a
      rw [← ha1] at htr_a hdet_a
      by_cases hp2 : (2 : k) = 0
      · refine ⟨LinearMap.det (Algebra.lsmul k k M a), ?_⟩
        have hd2 : (LinearMap.det (Algebra.lsmul k k M a)) ^ 2 =
            LinearMap.det (Algebra.lsmul k k M a) := by
          have h2k : ((2 : ℕ) : ZMod p) = 0 := hp2
          have hp_eq : p = 2 :=
            ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp
              ((ZMod.natCast_eq_zero_iff 2 p).mp h2k)).resolve_left (Fact.out : p.Prime).ne_one
          subst hp_eq
          exact ZMod.pow_card _
        have hsq : (χ₁ a - algebraMap k Kbar (LinearMap.det (Algebra.lsmul k k M a))) ^ 2 = 0 := by
          have h2K : (2 : Kbar) = 0 := by
            rw [← map_ofNat (algebraMap k Kbar) 2, hp2, map_zero]
          have hdet' : algebraMap k Kbar (LinearMap.det (Algebra.lsmul k k M a)) =
              χ₁ a * χ₁ a := hdet_a
          calc (χ₁ a - algebraMap k Kbar (LinearMap.det (Algebra.lsmul k k M a))) ^ 2
              = (χ₁ a) ^ 2 -
                  2 * χ₁ a * algebraMap k Kbar (LinearMap.det (Algebra.lsmul k k M a)) +
                  (algebraMap k Kbar (LinearMap.det (Algebra.lsmul k k M a))) ^ 2 := by ring
            _ = χ₁ a * χ₁ a -
                  0 * χ₁ a * algebraMap k Kbar (LinearMap.det (Algebra.lsmul k k M a)) +
                  algebraMap k Kbar ((LinearMap.det (Algebra.lsmul k k M a)) ^ 2) := by
                rw [h2K, sq, map_pow]
            _ = 2 * algebraMap k Kbar (LinearMap.det (Algebra.lsmul k k M a)) := by
                rw [← hdet', hd2]; ring
            _ = 0 := by rw [h2K, zero_mul]
        exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)).symm
      · refine ⟨(2 : k)⁻¹ * Algebra.repTrace k A M a, ?_⟩
        rw [map_mul, map_inv₀, show algebraMap k Kbar (2 : k) = 2 from map_ofNat _ 2, htr_a]
        have h2ne : (2 : Kbar) ≠ 0 := by
          intro h0
          apply hp2
          apply RingHom.injective (algebraMap k Kbar)
          rw [map_ofNat, h0, map_zero]
        change (2 : Kbar)⁻¹ * (χ₁ a + χ₁ a) = χ₁ a
        field_simp [h2ne]; ring
    have hS₁S₂_noniso : IsEmpty (S₁ ≃ₗ[AK] S₂) :=
      isEmpty_linearEquiv_of_oneDimCharacter_ne hS₁_dim hS₂_dim hχ_ne
    have hS₂S₁_noniso : IsEmpty (S₂ ≃ₗ[AK] S₁) := ⟨fun e ↦ hS₁S₂_noniso.false e.symm⟩
    have ha₀_ex : ∃ a₀ : A, oneDimCharacter hS₁_dim ((1 : Kbar) ⊗ₜ[k] a₀) ∉
        Set.range (algebraMap k Kbar) := by
      by_contra hall; push Not at hall
      exact not_forall_oneDimCharacter_mem_range hM S₁ hS₁_dim hall
    obtain ⟨a₀, ha₀⟩ := ha₀_ex
    let α := χ₁ a₀
    have hα_ne_range : α ∉ Set.range (algebraMap k Kbar) := ha₀
    have hα_pow_ne : α ^ p ≠ α := pow_prime_ne_self_of_not_mem_range hα_ne_range
    have hα_pow_eq : χ₂ a₀ = α ^ p := by
      obtain ⟨_, _, hchar_a₀⟩ := hinv a₀
      let P₀ := (Algebra.lsmul k k M a₀).charpoly
      have hroot1 : (P₀.map (algebraMap k Kbar)).eval α = 0 := by
        rw [hchar_a₀, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero]
        left; exact sub_self α
      have hroot2 : (P₀.map (algebraMap k Kbar)).eval (α ^ p) = 0 := by
        have hP₀_frob : (P₀.map (algebraMap k Kbar)).map (frobenius Kbar p) =
            P₀.map (algebraMap k Kbar) := by
          rw [Polynomial.map_map]; congr 1; ext c
          have hc : (c : ZMod p) ^ p = c := ZMod.pow_card c
          simp [frobenius_def, ← map_pow, hc]
        have hpow_eval : (P₀.map (algebraMap k Kbar)).eval (α ^ p) =
            ((P₀.map (algebraMap k Kbar)).eval α) ^ p := by
          conv_lhs => rw [← hP₀_frob]
          rw [Polynomial.eval_map, ← @frobenius_def Kbar _ p _ α,
            show eval₂ (frobenius Kbar p) ((frobenius Kbar p) α) (P₀.map (algebraMap k Kbar)) =
              frobenius Kbar p ((P₀.map (algebraMap k Kbar)).eval α) from by
              induction P₀.map (algebraMap k Kbar) using Polynomial.induction_on' with
              | add P Q hP hQ => simp [hP, hQ]
              | monomial n c =>
                simp only [eval₂_monomial, eval_monomial, map_mul, map_pow]]
          exact @frobenius_def Kbar _ p _ _
        rw [hpow_eval, hroot1, zero_pow (Fact.out : p.Prime).ne_zero]
      rw [hchar_a₀, eval_mul, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C,
        mul_eq_zero] at hroot2
      rcases hroot2 with h1 | h2
      · exact (hα_pow_ne (sub_eq_zero.mp h1)).elim
      · exact (sub_eq_zero.mp h2).symm
    have hα_pow_ne_range : α ^ p ∉ Set.range (algebraMap k Kbar) := by
      rintro ⟨c, hc⟩; apply hα_ne_range; refine ⟨c, ?_⟩
      have hpow : (α - algebraMap k Kbar c) ^ p = 0 := by
        rw [sub_pow_char, show (algebraMap k Kbar c) ^ p = algebraMap k Kbar c from by
          rw [← map_pow, ZMod.pow_card (c : ZMod p)], hc, sub_self]
      exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)).symm
    have : IsNoetherian AK MK := isNoetherian_of_tower Kbar inferInstance
    have : IsArtinian AK MK := isArtinian_of_tower Kbar inferInstance
    have : IsNoetherian AK NK := isNoetherian_of_tower Kbar inferInstance
    have : IsArtinian AK NK := isArtinian_of_tower Kbar inferInstance
    have hM_mult₁ : TauCeti.jordanHolderMultiplicity AK MK (ULift.{v} S₁) = 1 := by
      rw [TauCeti.jordanHolderMultiplicity_eq_submodule_add_quotient S₁,
        TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv
          (ULift.{v} S₁) (ULift.moduleEquiv (R := AK) (M := S₁)).symm,
        jordanHolderMultiplicity_eq_zero_of_isSimple_of_isEmpty
          ⟨fun e ↦ hS₂S₁_noniso.false (e.trans ULift.moduleEquiv)⟩, add_zero]
    have hM_mult₂ : TauCeti.jordanHolderMultiplicity AK MK (ULift.{v} S₂) = 1 := by
      rw [TauCeti.jordanHolderMultiplicity_eq_submodule_add_quotient S₁,
        jordanHolderMultiplicity_eq_zero_of_isSimple_of_isEmpty
          ⟨fun e ↦ hS₁S₂_noniso.false (e.trans ULift.moduleEquiv)⟩,
        TauCeti.jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv
          (ULift.{v} S₂) (ULift.moduleEquiv (R := AK) (M := S₂)).symm, zero_add]
    have hN_mult_ne : ∀ {S : Type w} [AddCommGroup S] [Module AK S] [IsSimpleModule AK S],
        TauCeti.jordanHolderMultiplicity AK MK (ULift.{v} S) = 1 →
        TauCeti.jordanHolderMultiplicity AK NK (ULift.{v} S) ≠ 0 := by
      intro S _ _ _ hS1 h0
      have : IsSimpleModule AK (ULift.{v} S) :=
        (ULift.moduleEquiv (R := AK) (M := S)).symm.isSimpleModule_iff.mp inferInstance
      have hm := hmod (ULift.{v} S)
      rw [hS1, h0, Nat.ModEq] at hm
      have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
      rw [Nat.mod_eq_of_lt hp1, Nat.zero_mod] at hm; omega
    have hN_mult₁_ne : TauCeti.jordanHolderMultiplicity AK NK (ULift.{v} S₁) ≠ 0 :=
      hN_mult_ne hM_mult₁
    have hN_mult₂_ne : TauCeti.jordanHolderMultiplicity AK NK (ULift.{v} S₂) ≠ 0 :=
      hN_mult_ne hM_mult₂
    have hNK_not_simple : ¬ IsSimpleModule AK NK := by
      intro hNKs
      have hne1 : IsEmpty (NK ≃ₗ[AK] ULift.{v} S₁) := ⟨fun e ↦ by
        have heq := LinearEquiv.finrank_eq (e.restrictScalars Kbar)
        have hul : Module.finrank Kbar (ULift.{v} S₁) = 1 := by
          rw [LinearEquiv.finrank_eq (ULift.moduleEquiv (R := Kbar) (M := S₁)), hS₁_dim]
        rw [hdimNK, hul] at heq; omega⟩
      exact hN_mult₁_ne (jordanHolderMultiplicity_eq_zero_of_isSimple_of_isEmpty hne1)
    obtain ⟨T₁, hT₁_dim, hT₂_dim⟩ :=
      exists_submodule_finrank_one_of_not_isSimple hdimNK hNK_not_simple
    let T₂ := NK ⧸ T₁
    have hT₁_simple : IsSimpleModule AK T₁ := isSimpleModule_of_finrank_eq_one hT₁_dim
    have hT₂_simple : IsSimpleModule AK T₂ := isSimpleModule_of_finrank_eq_one hT₂_dim
    have hT_or : ∀ (T : Type w) [AddCommGroup T] [Module AK T] [IsSimpleModule AK T],
        (∀ S [AddCommGroup S] [Module AK S] [IsSimpleModule AK S],
          TauCeti.jordanHolderMultiplicity AK T (ULift.{v} S) ≠ 0 →
            Nonempty (T ≃ₗ[AK] S)) := by
      intro T _ _ _ S _ _ _ hne
      obtain ⟨e⟩ := nonempty_linearEquiv_of_jordanHolderMultiplicity_ne_zero hne
      exact ⟨e.trans ULift.moduleEquiv⟩
    have hT₁_or : Nonempty (T₁ ≃ₗ[AK] S₁) ∨ Nonempty (T₁ ≃ₗ[AK] S₂) := by
      have hN1 := hN_mult₁_ne
      rw [TauCeti.jordanHolderMultiplicity_eq_submodule_add_quotient T₁] at hN1
      by_cases h1 : TauCeti.jordanHolderMultiplicity AK T₁ (ULift.{v} S₁) = 0
      · have h2 : TauCeti.jordanHolderMultiplicity AK T₂ (ULift.{v} S₁) ≠ 0 := by
          change TauCeti.jordanHolderMultiplicity AK T₁ (ULift.{v} S₁) +
            TauCeti.jordanHolderMultiplicity AK T₂ (ULift.{v} S₁) ≠ 0 at hN1
          rw [h1, zero_add] at hN1
          exact hN1
        obtain ⟨eT₂⟩ := hT_or T₂ S₁ h2
        have hN2 := hN_mult₂_ne
        rw [TauCeti.jordanHolderMultiplicity_eq_submodule_add_quotient T₁] at hN2
        have hT₂S₂ : IsEmpty (T₂ ≃ₗ[AK] ULift.{v} S₂) :=
          ⟨fun e ↦ hS₁S₂_noniso.false (eT₂.symm.trans (e.trans ULift.moduleEquiv))⟩
        rw [jordanHolderMultiplicity_eq_zero_of_isSimple_of_isEmpty hT₂S₂, add_zero] at hN2
        exact Or.inr (hT_or T₁ S₂ hN2)
      · exact Or.inl (hT_or T₁ S₁ h1)
    have hT₂_or : Nonempty (T₂ ≃ₗ[AK] S₁) ∨ Nonempty (T₂ ≃ₗ[AK] S₂) := by
      have hN2 := hN_mult₂_ne
      rw [TauCeti.jordanHolderMultiplicity_eq_submodule_add_quotient T₁] at hN2
      by_cases h2 : TauCeti.jordanHolderMultiplicity AK T₂ (ULift.{v} S₂) = 0
      · have h1 : TauCeti.jordanHolderMultiplicity AK T₁ (ULift.{v} S₂) ≠ 0 := by
          change TauCeti.jordanHolderMultiplicity AK T₁ (ULift.{v} S₂) +
            TauCeti.jordanHolderMultiplicity AK T₂ (ULift.{v} S₂) ≠ 0 at hN2
          rw [h2, add_zero] at hN2
          exact hN2
        obtain ⟨eT₁⟩ := hT_or T₁ S₂ h1
        have hN1 := hN_mult₁_ne
        rw [TauCeti.jordanHolderMultiplicity_eq_submodule_add_quotient T₁] at hN1
        have hT₁S₁ : IsEmpty (T₁ ≃ₗ[AK] ULift.{v} S₁) :=
          ⟨fun e ↦ hS₁S₂_noniso.false ((e.trans ULift.moduleEquiv).symm.trans eT₁)⟩
        rw [jordanHolderMultiplicity_eq_zero_of_isSimple_of_isEmpty hT₁S₁, zero_add] at hN1
        exact Or.inl (hT_or T₂ S₁ hN1)
      · exact Or.inr (hT_or T₂ S₂ h2)
    have hT_a₀ : ∀ {T : Type w} [AddCommGroup T] [Module Kbar T] [Module AK T]
        [IsScalarTower Kbar AK T] (hT : Module.finrank Kbar T = 1),
        (Nonempty (T ≃ₗ[AK] S₁) ∨ Nonempty (T ≃ₗ[AK] S₂)) →
        oneDimCharacter hT ((1 : Kbar) ⊗ₜ[k] a₀) ∉ Set.range (algebraMap k Kbar) := by
      intro T _ _ _ _ hT hor
      rcases hor with h | h
      · obtain ⟨e⟩ := h
        rw [oneDimCharacter_tmul_eq_of_linearEquiv hT hS₁_dim e a₀]; exact hα_ne_range
      · obtain ⟨e⟩ := h
        rw [oneDimCharacter_tmul_eq_of_linearEquiv hT hS₂_dim e a₀]
        change χ₂ a₀ ∉ Set.range (algebraMap k Kbar)
        rw [hα_pow_eq]; exact hα_pow_ne_range
    have hT₁_a₀ := hT_a₀ hT₁_dim hT₁_or
    have hT₂_a₀ := hT_a₀ hT₂_dim hT₂_or
    have hN_simple : IsSimpleModule A N := by
      by_contra hNnot
      obtain ⟨L, hL_dim, _⟩ := exists_submodule_finrank_one_of_not_isSimple hN hNnot
      let μ := (oneDimCharacter hL_dim) a₀
      have hL_nt : Nontrivial L := Module.nontrivial_of_finrank_pos (hL_dim ▸ one_pos)
      obtain ⟨n₀, hn₀⟩ := exists_ne (0 : L)
      have heig_N : Algebra.lsmul k k N a₀ n₀.val = μ • n₀.val :=
        congrArg Subtype.val (oneDimCharacter_smul hL_dim a₀ n₀)
      have hroot_N : ((Algebra.lsmul k k N a₀).charpoly.map (algebraMap k Kbar)).eval
          (algebraMap k Kbar μ) = 0 := by
        have haeval := LinearMap.aeval_self_charpoly (Algebra.lsmul k k N a₀)
        have h0 : Polynomial.aeval (Algebra.lsmul k k N a₀) (Algebra.lsmul k k N a₀).charpoly
            n₀.val = 0 := by rw [haeval, LinearMap.zero_apply]
        have hpow_act : ∀ j : ℕ, ((Algebra.lsmul k k N a₀) ^ j) n₀.val = (μ ^ j) • n₀.val := by
          intro j; induction j with
          | zero => simp
          | succ j ih =>
            rw [pow_succ', mul_apply_eq_comp, ih, map_smul, heig_N, smul_smul, pow_succ',
              mul_comm]
        have hpoly_act : ∀ P : Polynomial k,
            Polynomial.aeval (Algebra.lsmul k k N a₀) P n₀.val = (P.eval μ) • n₀.val := by
          intro P; induction P using Polynomial.induction_on' with
          | add P Q hP hQ => simp [map_add, hP, hQ, add_smul]
          | monomial j c =>
            simp only [aeval_monomial, eval_monomial]
            change c • ((Algebra.lsmul k k N a₀) ^ j) n₀.val = (c * μ ^ j) • n₀.val
            rw [hpow_act j, smul_smul]
        rw [hpoly_act] at h0
        have heval0 : (Algebra.lsmul k k N a₀).charpoly.eval μ = 0 :=
          (smul_eq_zero.mp h0).resolve_right (fun h ↦ hn₀ (Subtype.ext h))
        rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, heval0, map_zero]
      obtain ⟨_, _, hchar_N⟩ := upperTriangular_invariants_of_submodule_finrank_one hN T₁ hT₁_dim a₀
      rw [hchar_N, eval_mul, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C,
        mul_eq_zero] at hroot_N
      rcases hroot_N with h1 | h2
      · exact hT₁_a₀ ⟨μ, sub_eq_zero.mp h1⟩
      · exact hT₂_a₀ ⟨μ, sub_eq_zero.mp h2⟩
    obtain ⟨S₁', hS₁'_dim, _, ⟨eM⟩, ⟨eMq⟩⟩ :=
      frobenius_twist_split_of_finrank_two hM S₁ hS₁_dim ha₀
    obtain ⟨T₁', hT₁'_dim, _, ⟨eN⟩, ⟨eNq⟩⟩ :=
      frobenius_twist_split_of_finrank_two hN T₁ hT₁_dim hT₁_a₀
    have hS₁'_simple : IsSimpleModule AK S₁' := isSimpleModule_of_finrank_eq_one hS₁'_dim
    have hT₁'_simple : IsSimpleModule AK T₁' := isSimpleModule_of_finrank_eq_one hT₁'_dim
    have hS₁'_is_S₂ : Nonempty (S₁' ≃ₗ[AK] S₂) := by
      have hM2 := hM_mult₂
      rw [TauCeti.jordanHolderMultiplicity_eq_submodule_add_quotient S₁'] at hM2
      have : IsSimpleModule AK (MK ⧸ S₁') := (eMq.isSimpleModule_iff).mpr hS₁_simple
      have hq_ne : IsEmpty ((MK ⧸ S₁') ≃ₗ[AK] ULift.{v} S₂) :=
        ⟨fun e ↦ hS₁S₂_noniso.false (eMq.symm.trans (e.trans ULift.moduleEquiv))⟩
      rw [jordanHolderMultiplicity_eq_zero_of_isSimple_of_isEmpty hq_ne, add_zero] at hM2
      change TauCeti.jordanHolderMultiplicity AK (↥S₁') (ULift.{v} S₂) = 1 at hM2
      exact hT_or S₁' S₂ (by rw [hM2]; norm_num)
    obtain ⟨eS₁'⟩ := hS₁'_is_S₂
    have hMK_prod : Nonempty (MK ≃ₗ[AK] S₁ × S₂) :=
      ⟨eM.trans (LinearEquiv.prodCongr (LinearEquiv.refl AK S₁) eS₁')⟩
    have hNK_prod : Nonempty (NK ≃ₗ[AK] S₁ × S₂) := by
      rcases hT₁_or with h | h
      · obtain ⟨eT₁⟩ := h
        have hN2 := hN_mult₂_ne
        rw [TauCeti.jordanHolderMultiplicity_eq_submodule_add_quotient T₁'] at hN2
        have : IsSimpleModule AK (NK ⧸ T₁') := (eNq.isSimpleModule_iff).mpr hT₁_simple
        have hq_ne : IsEmpty ((NK ⧸ T₁') ≃ₗ[AK] ULift.{v} S₂) :=
          ⟨fun e ↦ hS₁S₂_noniso.false (eT₁.symm.trans (eNq.symm.trans (e.trans ULift.moduleEquiv)))⟩
        rw [jordanHolderMultiplicity_eq_zero_of_isSimple_of_isEmpty hq_ne, add_zero] at hN2
        obtain ⟨eT₁'⟩ := hT_or T₁' S₂ hN2
        exact ⟨eN.trans (LinearEquiv.prodCongr eT₁ eT₁')⟩
      · obtain ⟨eT₁⟩ := h
        have hN1 := hN_mult₁_ne
        rw [TauCeti.jordanHolderMultiplicity_eq_submodule_add_quotient T₁'] at hN1
        have : IsSimpleModule AK (NK ⧸ T₁') := (eNq.isSimpleModule_iff).mpr hT₁_simple
        have hq_ne : IsEmpty ((NK ⧸ T₁') ≃ₗ[AK] ULift.{v} S₁) :=
          ⟨fun e ↦ hS₁S₂_noniso.false
            ((eNq.symm.trans (e.trans ULift.moduleEquiv)).symm.trans eT₁)⟩
        rw [jordanHolderMultiplicity_eq_zero_of_isSimple_of_isEmpty hq_ne, add_zero] at hN1
        obtain ⟨eT₁'⟩ := hT_or T₁' S₁ hN1
        exact ⟨eN.trans ((LinearEquiv.prodCongr eT₁ eT₁').trans (LinearEquiv.prodComm AK S₂ S₁))⟩
    obtain ⟨eMK_prod⟩ := hMK_prod
    obtain ⟨eNK_prod⟩ := hNK_prod
    exact hstep hN_simple ⟨eMK_prod.trans eNK_prod.symm⟩

/-- **Two-dimensional modular Brauer–Nesbitt rigidity over $\mathbb{F}_p$**: for any prime $p$
(including $p = 2$) and any unital associative $\mathbb{F}_p$-algebra $A$, if $M$ and $N$ are
$2$-dimensional left $A$-modules over $\mathbb{F}_p$ such that $M$ is $A$-simple and
$\tau_M = \tau_N$, then $N$ is also $A$-simple and $M \simeq_A N$. -/
theorem nonempty_linearEquiv_of_repTrace_eq_of_isSimple_finrank_two
    {p : ℕ} [Fact p.Prime] {A : Type v} {M : Type w₁} {N : Type w₂}
    [Ring A] [Algebra (ZMod p) A]
    [AddCommGroup M] [Module (ZMod p) M] [Module A M] [IsScalarTower (ZMod p) A M]
    [IsSimpleModule A M] (hM : Module.finrank (ZMod p) M = 2)
    [AddCommGroup N] [Module (ZMod p) N] [Module A N] [IsScalarTower (ZMod p) A N]
    (hN : Module.finrank (ZMod p) N = 2)
    (htr : Algebra.repTrace (ZMod p) A M = Algebra.repTrace (ZMod p) A N) :
    IsSimpleModule A N ∧ Nonempty (M ≃ₗ[A] N) := by
  have : IsSimpleModule A (ULift.{w₂} M) :=
    (ULift.moduleEquiv (R := A) (M := M)).symm.isSimpleModule_iff.mp inferInstance
  have hres := nonempty_linearEquiv_of_repTrace_eq_of_isSimple_finrank_two_core
    (p := p) (A := A) (M := ULift.{w₂} M) (N := ULift.{w₁} N)
    (hM := by rw [LinearEquiv.finrank_eq (ULift.moduleEquiv (R := ZMod p) (M := M)), hM])
    (hN := by rw [LinearEquiv.finrank_eq (ULift.moduleEquiv (R := ZMod p) (M := N)), hN])
    (htr := by
      rw [Algebra.repTrace_congr (ULift.moduleEquiv (R := A) (M := M)),
        Algebra.repTrace_congr (ULift.moduleEquiv (R := A) (M := N)), htr])
  have hN_simple : IsSimpleModule A N :=
    ((ULift.moduleEquiv (R := A) (M := N)).isSimpleModule_iff).mp hres.1
  obtain ⟨e⟩ := hres.2
  exact ⟨hN_simple, ⟨(ULift.moduleEquiv (R := A) (M := M)).symm.trans
    (e.trans (ULift.moduleEquiv (R := A) (M := N)))⟩⟩

end ModularRigidity

/-! ### 4. Group-representation form of two-dimensional modular rigidity -/

section GroupRigidity

/-- **Group-representation form of two-dimensional modular rigidity**: for any prime $p$, group
(or monoid) $G$, and $2$-dimensional $\mathbb{F}_p$-linear representations $\rho_M, \rho_N$ of
$G$ such that $M$ is $G$-irreducible and $\mathrm{tr}(\rho_M(g)) = \mathrm{tr}(\rho_N(g))$ for
all $g \in G$, there exists a $G$-equivariant $\mathbb{F}_p$-linear equivalence
$e : M \xrightarrow{\sim} N$. -/
theorem nonempty_linearEquiv_of_trace_eq_of_isSimple_finrank_two
    {p : ℕ} [Fact p.Prime] {G : Type*} [Monoid G] {M : Type*} {N : Type*}
    [AddCommGroup M] [Module (ZMod p) M] (hM : Module.finrank (ZMod p) M = 2)
    [AddCommGroup N] [Module (ZMod p) N] (hN : Module.finrank (ZMod p) N = 2)
    (ρM : G →* (M →ₗ[ZMod p] M)) (ρN : G →* (N →ₗ[ZMod p] N))
    (hMirr : ∀ H : Submodule (ZMod p) M, (∀ g : G, ∀ m ∈ H, ρM g m ∈ H) → H = ⊥ ∨ H = ⊤)
    (htr : ∀ g : G, LinearMap.trace (ZMod p) M (ρM g) = LinearMap.trace (ZMod p) N (ρN g)) :
    ∃ e : M ≃ₗ[ZMod p] N, ∀ g m, e (ρM g m) = ρN g (e m) := by
  let k := ZMod p
  let A := MonoidAlgebra k G
  let rM : Representation k G M := ρM
  let rN : Representation k G N := ρN
  let M' := rM.asModule
  let N' := rN.asModule
  let eM : M' ≃ₗ[k] M := rM.asModuleEquiv
  let eN : N' ≃ₗ[k] N := rN.asModuleEquiv
  have hM'_dim : Module.finrank k M' = 2 := by rw [LinearEquiv.finrank_eq eM, hM]
  have hN'_dim : Module.finrank k N' = 2 := by rw [LinearEquiv.finrank_eq eN, hN]
  have hM'_simple : IsSimpleModule A M' := by
    rw [isSimpleModule_iff, isSimpleOrder_iff]
    have : Nontrivial M' := Module.nontrivial_of_finrank_pos (by rw [hM'_dim]; norm_num)
    refine ⟨inferInstance, fun H ↦ ?_⟩
    let H₀ : Submodule k M := (H.restrictScalars k).map eM.toLinearMap
    have hH₀ : ∀ g : G, ∀ m ∈ H₀, ρM g m ∈ H₀ := by
      intro g m hm
      obtain ⟨x, hx, rfl⟩ := hm
      refine ⟨(MonoidAlgebra.single g (1 : k)) • x, H.smul_mem _ hx, ?_⟩
      change eM ((MonoidAlgebra.single g (1 : k)) • x) = ρM g (eM x)
      have hs : eM ((MonoidAlgebra.single g (1 : k)) • x) =
          rM.asAlgebraHom (MonoidAlgebra.single g (1 : k)) (eM x) := rfl
      rw [hs, Representation.asAlgebraHom_single, one_smul]
    rcases hMirr H₀ hH₀ with hbot | htop
    · left; apply eq_bot_iff.mpr; intro x hx
      have hx0 : eM x ∈ H₀ := Submodule.mem_map_of_mem hx
      rw [hbot, Submodule.mem_bot] at hx0
      rw [Submodule.mem_bot]
      exact eM.injective (by simpa using hx0)
    · right; apply eq_top_iff.mpr; intro x _
      have hx0 : eM x ∈ H₀ := htop ▸ Submodule.mem_top
      obtain ⟨y, hy, hyx⟩ := hx0
      rwa [← eM.injective hyx]
  have htr' : Algebra.repTrace k A M' = Algebra.repTrace k A N' := by
    apply LinearMap.ext
    intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single g c =>
      have hM_single : Algebra.repTrace k A M' (MonoidAlgebra.single g c) =
          c * LinearMap.trace k M (ρM g) := by
        rw [Algebra.repTrace_apply, ← LinearMap.trace_conj' _ eM]
        have hconj : eM.conj (Algebra.lsmul k k M' (MonoidAlgebra.single g c)) = c • ρM g := by
          ext m
          simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            Algebra.lsmul_apply, LinearMap.smul_apply]
          have hs : eM ((MonoidAlgebra.single g c) • eM.symm m) =
              rM.asAlgebraHom (MonoidAlgebra.single g c) (eM (eM.symm m)) := rfl
          rw [hs, Representation.asAlgebraHom_single, LinearEquiv.apply_symm_apply]
          rfl
        rw [hconj, map_smul, smul_eq_mul]
      have hN_single : Algebra.repTrace k A N' (MonoidAlgebra.single g c) =
          c * LinearMap.trace k N (ρN g) := by
        rw [Algebra.repTrace_apply, ← LinearMap.trace_conj' _ eN]
        have hconj : eN.conj (Algebra.lsmul k k N' (MonoidAlgebra.single g c)) = c • ρN g := by
          ext n
          simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            Algebra.lsmul_apply, LinearMap.smul_apply]
          have hs : eN ((MonoidAlgebra.single g c) • eN.symm n) =
              rN.asAlgebraHom (MonoidAlgebra.single g c) (eN (eN.symm n)) := rfl
          rw [hs, Representation.asAlgebraHom_single, LinearEquiv.apply_symm_apply]
          rfl
        rw [hconj, map_smul, smul_eq_mul]
      rw [hM_single, hN_single, htr g]
  have : IsSimpleModule A M' := hM'_simple
  obtain ⟨_, ⟨φ⟩⟩ := nonempty_linearEquiv_of_repTrace_eq_of_isSimple_finrank_two
    (p := p) (A := A) (M := M') (N := N') hM'_dim hN'_dim htr'
  let e : M ≃ₗ[k] N := eM.symm.trans ((φ.restrictScalars k).trans eN)
  refine ⟨e, fun g m ↦ ?_⟩
  change eN (φ (eM.symm (ρM g m))) = ρN g (eN (φ (eM.symm m)))
  have hm : eM.symm (ρM g m) = (MonoidAlgebra.single g (1 : k)) • eM.symm m := by
    apply eM.injective
    rw [LinearEquiv.apply_symm_apply]
    have hs : eM ((MonoidAlgebra.single g (1 : k)) • eM.symm m) =
        rM.asAlgebraHom (MonoidAlgebra.single g (1 : k)) (eM (eM.symm m)) := rfl
    rw [hs, Representation.asAlgebraHom_single, one_smul, LinearEquiv.apply_symm_apply]
  rw [hm, φ.map_smul]
  have hn : eN ((MonoidAlgebra.single g (1 : k)) • φ (eM.symm m)) =
      ρN g (eN (φ (eM.symm m))) := by
    have hs : eN ((MonoidAlgebra.single g (1 : k)) • φ (eM.symm m)) =
        rN.asAlgebraHom (MonoidAlgebra.single g (1 : k)) (eN (φ (eM.symm m))) := rfl
    rw [hs, Representation.asAlgebraHom_single, one_smul]
  exact hn

end GroupRigidity

end PaperLib.RepresentationTheory

