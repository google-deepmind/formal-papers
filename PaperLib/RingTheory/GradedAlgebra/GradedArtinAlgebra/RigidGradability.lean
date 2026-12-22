module

public import PaperLib.RingTheory.GradedAlgebra.GradedArtinAlgebra.Basic
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import PaperLib.AlgebraicGeometry.ModuliCurveK3.VeroneseLagrange.MatrixRank
import PaperLib.LinearAlgebra.LinearMap.BaseChange
import PaperLib.RingTheory.GradedAlgebra.GradedArtinAlgebra.AmiotOppermann
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.Domain
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Algebra.Category.ModuleCat.Ext.Extension
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.Algebra.DualNumber.Grading
import TauCeti.Algebra.Matrix.BaseChange

/-!
# Gradability of Rigid Modules over Finite-Dimensional Graded Algebras

Every finitely generated rigid module (`Ext¹(M, M) = 0`) over a finite-dimensional `ℤ`-graded
algebra over an algebraically closed field admits a compatible grading (the Amiot–Oppermann
gradability theorem).

The proof is characteristic-free:
1. Vanishing of `Ext¹(M, M)` splits every `k`-linear Hochschild 1-cocycle `c : B → End_k(M)` as
   an inner commutator `b • g(-) - g(b • -)`.
2. Inductively solving `uⁿ`-discrepancy cocycles builds a formal power series
   `G(u) = ∑ g_n uⁿ ∈ End_k(M)⟦u⟧` with `g₀ = id` satisfying
   `G(u) ∘ ρ(b) = (1 + u)ⁱ • (ρ(b) ∘ G(u))` on each homogeneous component `𝒜 i`.
3. Passing to a matrix representation over `k⟦u⟧ ⊆ k⸨u⸩`, flatness of `k⟮u⟯ → k⸨u⸩` and
   Zariski-density over the infinite field `k⟮u⟯` descend `G` to a nonsingular polynomial matrix
   `H(u) ∈ M_d(k[u])` satisfying `(1 + u)^{N + deg j} ρ(b_j) H(u) = (1 + u)^N H(u) ρ(b_j)`.
4. Since `[IsAlgClosed k]`, `k` is infinite, yielding infinitely many specializations `s = 1 + α`
   in `kˣ` with `(twistFunctor 𝒜 s).obj M ≅ M`, whence `IsGradable 𝒜 M` by the Amiot–Oppermann
   gradability criterion (`PaperLib.GradedModuleCat.exists_gradedModule_of_infinite_twist_iso`).

## Main results

* `PaperLib.GradedAlgebra.exists_commutator_eq_of_subsingleton_ext`: splitting of `k`-linear
  Hochschild 1-cocycles with values in `Module.End k M` when `Ext¹(M, M) = 0`.
* `PaperLib.GradedAlgebra.exists_powerSeries_twist_intertwining`: inductive construction of the
  formal power series intertwiner `G(u)` with `g 0 = LinearMap.id`.
* `PaperLib.GradedAlgebra.exists_poly_matrix_intertwining_of_powerSeries`: flatness descent from
  `PowerSeries k` through `LaurentSeries k` and `RatFunc k` to a nonsingular polynomial matrix.
* `PaperLib.GradedAlgebra.isGradable_of_subsingleton_ext`: gradability of rigid finite-dimensional
  modules over finite-dimensional `ℤ`-graded algebras over an algebraically closed field.
* `PaperLib.GradedAlgebra.exists_gradedModule_of_subsingleton_ext`: unfolded existential form.

## References

* C. Amiot and S. Oppermann, *The image of the derived category in the cluster category*, Int.
  Math. Res. Not. IMRN (2013), no. 4, 733–760, DOI `10.1093/imrn/rns010`.
* C. Amiot and S. Oppermann, *Cluster equivalence and graded derived equivalence*, Doc. Math. 19
  (2014), 1155–1206, DOI `10.4171/dm/478`.
* Weiheng Xia, *The Auslander--Reiten conjecture for quantum complete intersections*,
  arXiv:2609.24007 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.GradedAlgebra

open CategoryTheory CategoryTheory.Abelian
open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal)
open scoped Polynomial PowerSeries LaurentSeries TensorProduct

universe u

/-! ### Part 1: Splitting Hochschild 1-cocycles via `Ext¹(M, M) = 0` -/

section CocycleSplitting

@[ext]
private structure CocycleExtension {k B M : Type*} [Semiring k] [AddCommMonoid M]
    [Module k M] (_c : B → Module.End k M) where
  fst : M
  snd : M

private def cocycleExtensionEquivProd {k B M : Type*} [Semiring k] [AddCommMonoid M]
    [Module k M] (c : B → Module.End k M) :
    CocycleExtension c ≃ M × M where
  toFun x := (x.fst, x.snd)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instAddCommGroupCocycleExtension {k B M : Type*} [Semiring k]
    [AddCommGroup M] [Module k M] (c : B → Module.End k M) :
    AddCommGroup (CocycleExtension c) :=
  (cocycleExtensionEquivProd c).addCommGroup

@[simp] private theorem cocycleExt_fst_zero {k B M : Type*} [Semiring k] [AddCommGroup M]
    [Module k M] (c : B → Module.End k M) : (0 : CocycleExtension c).fst = 0 := rfl

@[simp] private theorem cocycleExt_snd_zero {k B M : Type*} [Semiring k] [AddCommGroup M]
    [Module k M] (c : B → Module.End k M) : (0 : CocycleExtension c).snd = 0 := rfl

@[simp] private theorem cocycleExt_fst_add {k B M : Type*} [Semiring k] [AddCommGroup M]
    [Module k M] (c : B → Module.End k M) (x y : CocycleExtension c) :
    (x + y).fst = x.fst + y.fst := rfl

@[simp] private theorem cocycleExt_snd_add {k B M : Type*} [Semiring k] [AddCommGroup M]
    [Module k M] (c : B → Module.End k M) (x y : CocycleExtension c) :
    (x + y).snd = x.snd + y.snd := rfl

@[simp] private theorem cocycleExt_fst_neg {k B M : Type*} [Semiring k] [AddCommGroup M]
    [Module k M] (c : B → Module.End k M) (x : CocycleExtension c) :
    (-x).fst = -x.fst := rfl

@[simp] private theorem cocycleExt_snd_neg {k B M : Type*} [Semiring k] [AddCommGroup M]
    [Module k M] (c : B → Module.End k M) (x : CocycleExtension c) :
    (-x).snd = -x.snd := rfl

/-- A `k`-linear Hochschild 1-cocycle `c : B →ₗ[k] Module.End k M` splits as an inner
commutator `b • g(-) - g(b • -)` whenever `Ext¹_B(M, M) = 0`. -/
theorem exists_commutator_eq_of_subsingleton_ext {k : Type*} [CommRing k]
    {B : Type u} [Ring B] [Algebra k B]
    (M : ModuleCat.{u} B) [Module k M] [IsScalarTower k B M]
    (hExt : Subsingleton (CategoryTheory.Abelian.Ext.{u} M M 1))
    (c : B →ₗ[k] Module.End k M)
    (hc : ∀ (a b : B) (m : M), c (a * b) m = a • c b m + c a (b • m)) :
    ∃ g : Module.End k M, ∀ (b : B) (m : M), c b m = b • g m - g (b • m) := by
  have hc1 : c 1 = 0 := by
    ext m
    have h1 := hc 1 1 m
    rw [one_mul, one_smul, one_smul] at h1
    exact (add_left_cancel (by simpa using h1.symm : c 1 m + c 1 m = c 1 m + 0))
  let _ : SMul B (CocycleExtension c) := ⟨fun b x ↦ ⟨b • x.fst + c b x.snd, b • x.snd⟩⟩
  have hsmul_fst (b : B) (x : CocycleExtension c) :
      (b • x).fst = b • x.fst + c b x.snd := rfl
  have hsmul_snd (b : B) (x : CocycleExtension c) : (b • x).snd = b • x.snd := rfl
  let _ : Module B (CocycleExtension c) :=
    { one_smul := fun x ↦ by ext <;> simp [hsmul_fst, hsmul_snd, hc1]
      mul_smul := fun a b x ↦ by
        ext
        · simp only [hsmul_fst, hsmul_snd, hc, mul_smul, smul_add]
          abel
        · simp [hsmul_snd, mul_smul]
      smul_zero := fun a ↦ by ext <;> simp [hsmul_fst, hsmul_snd]
      smul_add := fun a x y ↦ by
        ext
        · simp only [hsmul_fst, cocycleExt_fst_add, cocycleExt_snd_add, smul_add,
            LinearMap.map_add]
          abel
        · simp [hsmul_snd, smul_add]
      add_smul := fun a b x ↦ by
        ext
        · simp only [hsmul_fst, cocycleExt_fst_add, add_smul, LinearMap.map_add,
            LinearMap.add_apply]
          abel
        · simp [hsmul_snd, cocycleExt_snd_add, add_smul]
      zero_smul := fun x ↦ by ext <;> simp [hsmul_fst, hsmul_snd] }
  let ι : M →ₗ[B] CocycleExtension c :=
    { toFun := fun m ↦ ⟨m, 0⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun b m ↦ by ext <;> simp [hsmul_fst, hsmul_snd] }
  let π : CocycleExtension c →ₗ[B] M :=
    { toFun := fun x ↦ x.snd
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let S := ModuleCat.shortComplexOfCompEqZero ι π (by ext; rfl)
  have hS : S.ShortExact := by
    refine ModuleCat.shortComplex_shortExact S (fun x ↦ ⟨fun hx ↦ ⟨x.fst, ?_⟩, ?_⟩)
      (fun m₁ m₂ hm ↦ by simpa [S, ι] using congrArg CocycleExtension.fst hm)
      fun m₂ ↦ ⟨⟨0, m₂⟩, rfl⟩
    · ext
      · rfl
      · exact hx.symm
    · rintro ⟨m, rfl⟩; rfl
  obtain ⟨ψ, hψ⟩ := hS.moduleCat_exists_comp_eq_of_ext_eq_zero
    (fun x ↦ Subsingleton.elim x 0) (LinearMap.id : (M : Type u) →ₗ[B] M)
  have hψ_ι (m : M) : ψ ⟨m, 0⟩ = m := LinearMap.congr_fun hψ m
  have hc_alg (r : k) : c (algebraMap k B r) = 0 := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hc1, smul_zero]
  let g : Module.End k M :=
    { toFun := fun m ↦ ψ ⟨0, m⟩
      map_add' := fun m₁ m₂ ↦ by
        have hadd : (⟨0, m₁ + m₂⟩ : CocycleExtension c) = ⟨0, m₁⟩ + ⟨0, m₂⟩ := by
          ext <;> simp
        rw [hadd, map_add]
      map_smul' := fun r m ↦ by
        have hr : algebraMap k B r • (⟨0, m⟩ : CocycleExtension c) = ⟨0, r • m⟩ := by
          ext
          · simp [hsmul_fst, hc_alg]
          · simp [hsmul_snd]
        change ψ ⟨0, r • m⟩ = r • ψ ⟨0, m⟩
        rw [← hr, ψ.map_smul, IsScalarTower.algebraMap_smul] }
  refine ⟨g, fun b m ↦ ?_⟩
  have hdecomp : b • (⟨0, m⟩ : CocycleExtension c) = ⟨c b m, 0⟩ + ⟨0, b • m⟩ := by
    ext <;> simp [hsmul_fst, hsmul_snd]
  have hact := congrArg ψ hdecomp
  rw [ψ.map_smul, map_add, hψ_ι] at hact
  exact eq_sub_of_add_eq hact.symm

end CocycleSplitting

/-! ### Part 2: Formal power series intertwining `G(u)` -/

section PowerSeriesIntertwiner

private def lsmulAlgHom (k : Type*) [CommRing k] {B : Type*} [Ring B] [Algebra k B]
    (M : Type*) [AddCommGroup M] [Module B M] [Module k M] [IsScalarTower k B M] :
    B →ₐ[k] Module.End k M where
  toFun b :=
    { toFun := fun m ↦ b • m
      map_add' := smul_add b
      map_smul' := fun r m ↦ by
        change b • r • m = r • b • m
        rw [← IsScalarTower.algebraMap_smul B r m, ← IsScalarTower.algebraMap_smul B r (b • m),
          ← mul_smul, ← mul_smul, Algebra.commutes] }
  map_one' := LinearMap.ext fun _ ↦ one_smul B _
  map_mul' a b := LinearMap.ext fun _ ↦ mul_smul a b _
  map_zero' := LinearMap.ext fun _ ↦ zero_smul B _
  map_add' a b := LinearMap.ext fun _ ↦ add_smul a b _
  commutes' r := LinearMap.ext fun m ↦ IsScalarTower.algebraMap_smul B r m

private lemma lsmulAlgHom_apply {k B M : Type*} [CommRing k] [Ring B] [Algebra k B]
    [AddCommGroup M] [Module B M] [Module k M] [IsScalarTower k B M] (b : B) (m : M) :
    lsmulAlgHom k M b m = b • m := rfl

private lemma coeff_zero_zpow_unit_eq_one {k : Type*} [Field k]
    {u : (PowerSeries k)ˣ} (hu : (u : PowerSeries k) = 1 + PowerSeries.X) (i : ℤ) :
    PowerSeries.coeff 0 ((u ^ i : (PowerSeries k)ˣ) : PowerSeries k) = 1 := by
  let f : (PowerSeries k)ˣ →* kˣ := Units.map PowerSeries.constantCoeff.toMonoidHom
  have hfu : f u = 1 := Units.ext <| by
    change PowerSeries.constantCoeff (u : PowerSeries k) = 1
    rw [hu, map_add, map_one, PowerSeries.constantCoeff_X, add_zero]
  have hval : ((f (u ^ i) : kˣ) : k) = 1 := by rw [map_zpow, hfu, one_zpow, Units.val_one]
  have hconst : PowerSeries.constantCoeff ((u ^ i : (PowerSeries k)ˣ) : PowerSeries k) = 1 :=
    hval
  rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- If `Ext¹_B(M, M) = 0` and `u = 1 + X ∈ (PowerSeries k)ˣ`, there exists a formal power
series `G = ∑ gₙ Xⁿ` with `g₀ = id` satisfying `G ∘ ρ(b) = uⁱ • (ρ(b) ∘ G)` on `𝒜 i`. -/
theorem exists_powerSeries_twist_intertwining {k : Type*} [Field k]
    {B : Type u} [Ring B] [Algebra k B] (𝒜 : ℤ → Submodule k B) [GradedAlgebra 𝒜]
    (M : ModuleCat.{u} B) [Module k M] [IsScalarTower k B M]
    (hExt : Subsingleton (CategoryTheory.Abelian.Ext.{u} M M 1))
    {u : (PowerSeries k)ˣ} (hu : (u : PowerSeries k) = 1 + PowerSeries.X) :
    ∃ g : ℕ → Module.End k M, g 0 = LinearMap.id ∧
      ∀ (n : ℕ) (i : ℤ) (b : B), b ∈ 𝒜 i → ∀ m : M,
        g n (b • m) = ∑ p ∈ antidiagonal n,
          PowerSeries.coeff p.1 ((u ^ i : (PowerSeries k)ˣ) : PowerSeries k) • (b • g p.2 m) := by
  let ρ : B →ₐ[k] Module.End k M := lsmulAlgHom k M
  let θ : ℤ → ℕ → k := fun i n ↦ PowerSeries.coeff n ((u ^ i : (PowerSeries k)ˣ) : PowerSeries k)
  let ι : k →+* Module.End k M := algebraMap k (Module.End k M)
  let Φ : ℤ → B → PowerSeries (Module.End k M) := fun i a ↦
    PowerSeries.map ι ((u ^ i : (PowerSeries k)ˣ) : PowerSeries k) * PowerSeries.C (ρ a)
  have hθ0 (i : ℤ) : θ i 0 = 1 := coeff_zero_zpow_unit_eq_one hu i
  have hΦ_comm (f : PowerSeries k) (T : Module.End k M) :
      PowerSeries.map ι f * PowerSeries.C T = PowerSeries.C T * PowerSeries.map ι f := by
    ext m
    simp only [PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, ι,
      Algebra.commutes]
  have hΦ_mul (i j : ℤ) (a b : B) : Φ (i + j) (a * b) = Φ i a * Φ j b := by
    simp only [Φ, zpow_add, Units.val_mul, map_mul]
    rw [mul_assoc (PowerSeries.map ι _), ← mul_assoc (PowerSeries.map ι _) (PowerSeries.C _),
      hΦ_comm _ (ρ a), mul_assoc, ← mul_assoc]
  have hΦ_coeff0 (i : ℤ) (a : B) : PowerSeries.coeff 0 (Φ i a) = ρ a := by
    dsimp only [Φ]
    rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_map]
    have h0 : PowerSeries.coeff 0 ((u ^ i : (PowerSeries k)ˣ) : PowerSeries k) = 1 := hθ0 i
    rw [h0, map_one, one_mul]
  have hex : ∀ (n : ℕ) (prev : Fin (n + 1) → Module.End k M),
      (prev ⟨0, Nat.zero_lt_succ n⟩ = LinearMap.id ∧
        ∀ m : Fin (n + 1), ∀ (i : ℤ) (b : B), b ∈ 𝒜 i →
          prev m ∘ₗ ρ b = ∑ p ∈ antidiagonal m.val,
            if hp : p.2 ≤ m.val then θ i p.1 • (ρ b ∘ₗ prev ⟨p.2, Nat.lt_of_le_of_lt hp m.isLt⟩)
            else 0) →
      ∃ next : Module.End k M, ∀ (i : ℤ) (b : B), b ∈ 𝒜 i →
        next ∘ₗ ρ b = ρ b ∘ₗ next + ∑ p ∈ antidiagonal (n + 1),
          if hp : p.2 ≤ n then θ i p.1 • (ρ b ∘ₗ prev ⟨p.2, Nat.lt_succ_of_le hp⟩) else 0 := by
    intro n prev ⟨_, hprev⟩
    let h : ℕ → Module.End k M := fun m ↦ if hm : m ≤ n then prev ⟨m, Nat.lt_succ_of_le hm⟩ else 0
    let H : PowerSeries (Module.End k M) := PowerSeries.mk h
    have hH_succ : PowerSeries.coeff (n + 1) H = 0 := by
      simp [H, h, show ¬ (n + 1 ≤ n) by omega]
    let cPiece (i : ℤ) : 𝒜 i →ₗ[k] Module.End k M :=
      { toFun := fun x ↦ ∑ p ∈ antidiagonal (n + 1), θ i p.1 • (ρ x.val ∘ₗ h p.2)
        map_add' := fun x y ↦ by
          simp only [Submodule.coe_add, map_add, LinearMap.add_comp, smul_add,
            Finset.sum_add_distrib]
        map_smul' := fun r x ↦ by
          simp only [SetLike.val_smul, map_smul, LinearMap.smul_comp, smul_comm _ r,
            Finset.smul_sum, RingHom.id_apply] }
    let c : B →ₗ[k] Module.End k M :=
      (DirectSum.toModule k ℤ (Module.End k M) cPiece) ∘ₗ
        (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap
    have hc_hom {i : ℤ} {x : B} (hx : x ∈ 𝒜 i) :
        c x = ∑ p ∈ antidiagonal (n + 1), θ i p.1 • (ρ x ∘ₗ h p.2) := by
      simp [c, DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem 𝒜 hx,
        ← DirectSum.lof_eq_of k ℤ (fun j ↦ 𝒜 j), cPiece]
    let Δ (i : ℤ) (x : B) : PowerSeries (Module.End k M) :=
      Φ i x * H - H * PowerSeries.C (ρ x)
    have hΔ_lt (i : ℤ) {x : B} (hx : x ∈ 𝒜 i) {m : ℕ} (hm : m ≤ n) :
        PowerSeries.coeff m (Δ i x) = 0 := by
      dsimp only [Δ]
      rw [map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk]
      have hlhs : ∑ p ∈ antidiagonal m,
          PowerSeries.coeff p.1 (Φ i x) * PowerSeries.coeff p.2 H =
          ∑ p ∈ antidiagonal m, θ i p.1 • (ρ x ∘ₗ h p.2) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [Φ, H, θ, PowerSeries.coeff_mul_C, PowerSeries.coeff_map, PowerSeries.coeff_mk,
          ι, ← Algebra.smul_def, smul_mul_assoc, Module.End.mul_eq_comp]
      rw [hlhs]
      have hm_eq := hprev ⟨m, Nat.lt_succ_of_le hm⟩ i x hx
      have hhm : h m = prev ⟨m, Nat.lt_succ_of_le hm⟩ := by simp only [h, hm, ↓reduceDIte]
      rw [hhm, Module.End.mul_eq_comp, hm_eq]
      refine sub_eq_zero.mpr (Finset.sum_congr rfl fun p hp ↦ ?_)
      have hp2m : p.2 ≤ m := Nat.le_of_add_left_le (mem_antidiagonal.mp hp).le
      have hp2n : p.2 ≤ n := hp2m.trans hm
      simp only [h, hp2n, hp2m, ↓reduceDIte]
    have hΔ_succ (i : ℤ) {x : B} (hx : x ∈ 𝒜 i) :
        PowerSeries.coeff (n + 1) (Δ i x) = c x := by
      rw [hc_hom hx]
      dsimp only [Δ]
      rw [map_sub, PowerSeries.coeff_mul_C, hH_succ, zero_mul, sub_zero,
        PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [Φ, H, θ, PowerSeries.coeff_mul_C, PowerSeries.coeff_map, PowerSeries.coeff_mk,
        ι, ← Algebra.smul_def, smul_mul_assoc, Module.End.mul_eq_comp]
    have hc_cocycle_hom {i j : ℤ} {a b : B} (ha : a ∈ 𝒜 i) (hb : b ∈ 𝒜 j) :
        c (a * b) = ρ a ∘ₗ c b + c a ∘ₗ ρ b := by
      have hab : a * b ∈ 𝒜 (i + j) := SetLike.GradedMul.mul_mem ha hb
      rw [← hΔ_succ (i + j) hab, ← hΔ_succ j hb, ← hΔ_succ i ha]
      have hid : Δ (i + j) (a * b) = Φ i a * Δ j b + Δ i a * PowerSeries.C (ρ b) := by
        simp only [Δ, mul_sub, sub_mul, hΦ_mul, map_mul, mul_assoc]
        abel
      rw [hid, map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul]
      have hfirst : ∑ p ∈ antidiagonal (n + 1),
          PowerSeries.coeff p.1 (Φ i a) * PowerSeries.coeff p.2 (Δ j b) =
          ρ a * PowerSeries.coeff (n + 1) (Δ j b) := by
        rw [Finset.sum_eq_single (0, n + 1)]
        · rw [hΦ_coeff0]
        · rintro ⟨r, s⟩ hrs hne
          have hrs_eq : r + s = n + 1 := mem_antidiagonal.mp hrs
          have hs : s ≤ n := by
            by_contra hs_gt
            have : s = n + 1 := by omega
            have : r = 0 := by omega
            exact hne (by ext <;> simp [*])
          rw [hΔ_lt j hb hs, mul_zero]
        · intro hmem; exact (hmem (mem_antidiagonal.mpr (zero_add _))).elim
      rw [hfirst]
      rfl
    have hc_cocycle (a b : B) (m : M) : c (a * b) m = a • c b m + c a (b • m) := by
      suffices hlin : c (a * b) = ρ a ∘ₗ c b + c a ∘ₗ ρ b from
        LinearMap.congr_fun hlin m
      induction a using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | add a₁ a₂ ih₁ ih₂ => simp [add_mul, map_add, LinearMap.add_comp, ih₁, ih₂]; abel
      | @homogeneous i a =>
        induction b using DirectSum.Decomposition.inductionOn 𝒜 with
        | zero => simp
        | add b₁ b₂ ih₁ ih₂ => simp [mul_add, map_add, LinearMap.comp_add, ih₁, ih₂]; abel
        | @homogeneous j b => exact hc_cocycle_hom a.property b.property
    obtain ⟨g', hg'⟩ := exists_commutator_eq_of_subsingleton_ext M hExt c hc_cocycle
    refine ⟨-g', fun i b hb ↦ ?_⟩
    have hcb : c b = (-g') ∘ₗ ρ b - ρ b ∘ₗ (-g') := by
      ext m
      simpa [ρ, lsmulAlgHom_apply, sub_neg_eq_add, sub_eq_add_neg, add_comm] using hg' b m
    rw [eq_add_of_sub_eq' hcb.symm, hc_hom hb]
    refine congrArg (fun x ↦ ρ b ∘ₗ (-g') + x) (Finset.sum_congr rfl fun p _ ↦ ?_)
    dsimp only [h]
    split_ifs <;> simp
  let Inv (n : ℕ) (f : Fin (n + 1) → Module.End k M) : Prop :=
    f ⟨0, Nat.zero_lt_succ n⟩ = LinearMap.id ∧
      ∀ m : Fin (n + 1), ∀ (i : ℤ) (b : B), b ∈ 𝒜 i →
        f m ∘ₗ ρ b = ∑ p ∈ antidiagonal m.val,
          if hp : p.2 ≤ m.val then θ i p.1 • (ρ b ∘ₗ f ⟨p.2, Nat.lt_of_le_of_lt hp m.isLt⟩) else 0
  let seq : ∀ n : ℕ, { f : Fin (n + 1) → Module.End k M // Inv n f } := Nat.rec
    ⟨fun _ ↦ LinearMap.id, ⟨rfl, fun m i b _ ↦ by
      have _hm0 : m.val = 0 := Nat.lt_one_iff.mp m.isLt
      simp [hθ0]⟩⟩
    fun n ⟨prev, hprev⟩ ↦
      let next := Classical.choose (hex n prev hprev)
      have hnext := Classical.choose_spec (hex n prev hprev)
      let nextSeq : Fin (n + 2) → Module.End k M :=
        Fin.snoc (α := fun _ ↦ Module.End k M) prev next
      ⟨nextSeq, by
        refine ⟨?_, fun m i b hb ↦ ?_⟩
        · simpa [nextSeq, Fin.snoc_castSucc] using hprev.1
        · rcases Nat.lt_succ_iff_lt_or_eq.mp m.isLt with hm | hm
          · have hm_eq : m = Fin.castSucc ⟨m.val, hm⟩ := Fin.ext rfl
            rw [hm_eq]
            dsimp only [nextSeq]
            rw [Fin.snoc_castSucc, hprev.2 ⟨m.val, hm⟩ i b hb]
            dsimp only [Fin.val_castSucc]
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hp2 : p.2 ≤ m.val := Nat.le_of_add_left_le (mem_antidiagonal.mp hp).le
            simp only [hp2, ↓reduceDIte]
            change _ = θ i p.1 • (ρ b ∘ₗ nextSeq (Fin.castSucc ⟨p.2, Nat.lt_of_le_of_lt hp2 hm⟩))
            dsimp only [nextSeq]
            rw [Fin.snoc_castSucc]
          · have hm_eq : m = Fin.last (n + 1) := Fin.ext hm
            rw [hm_eq]
            dsimp only [nextSeq]
            rw [Fin.snoc_last, hnext i b hb]
            have hlast : ∑ p ∈ antidiagonal (n + 1),
                (if hp : p.2 ≤ n + 1 then
                  θ i p.1 • (ρ b ∘ₗ nextSeq ⟨p.2, Nat.lt_of_le_of_lt hp
                    (Nat.lt_succ_self (n + 1))⟩)
                else 0) =
                ρ b ∘ₗ next + ∑ p ∈ antidiagonal (n + 1),
                  if hp : p.2 ≤ n then θ i p.1 • (ρ b ∘ₗ prev ⟨p.2, Nat.lt_succ_of_le hp⟩)
                  else 0 := by
              rw [Finset.Nat.sum_antidiagonal_succ]
              have hle_self : n + 1 ≤ n + 1 := le_rfl
              simp only [hle_self, ↓reduceDIte, hθ0, one_smul]
              change ρ b ∘ₗ nextSeq (Fin.last (n + 1)) + _ = _
              dsimp only [nextSeq]
              rw [Fin.snoc_last]
              congr 1
              rw [Finset.Nat.sum_antidiagonal_succ]
              have hnot : ¬ (n + 1 ≤ n) := by omega
              simp only [hnot, ↓reduceDIte, zero_add]
              refine Finset.sum_congr rfl fun p hp ↦ ?_
              have hp2 : p.2 ≤ n := Nat.le_of_add_left_le (mem_antidiagonal.mp hp).le
              have hp2' : p.2 ≤ n + 1 := hp2.trans (Nat.le_succ n)
              simp only [hp2, hp2', ↓reduceDIte]
              change θ i (p.1 + 1) •
                (ρ b ∘ₗ nextSeq (Fin.castSucc ⟨p.2, Nat.lt_succ_of_le hp2⟩)) = _
              dsimp only [nextSeq]
              rw [Fin.snoc_castSucc]
            exact hlast.symm⟩
  let g : ℕ → Module.End k M := fun n ↦ (seq n).val (Fin.last n)
  have hg_compat : ∀ (n m : ℕ) (hm : m ≤ n),
      (seq n).val ⟨m, Nat.lt_succ_of_le hm⟩ = g m := by
    intro n
    induction n with
    | zero =>
      intro m hm
      obtain rfl : m = 0 := Nat.le_zero.mp hm
      rfl
    | succ n ih =>
      intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hm) with hm' | hm'
      · have hle : m ≤ n := Nat.lt_succ_iff.mp hm'
        have hcast : (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (n + 2)) =
            Fin.castSucc ⟨m, Nat.lt_succ_of_le hle⟩ := rfl
        change (Fin.snoc (α := fun _ ↦ Module.End k M) (seq n).val _)
            ⟨m, Nat.lt_succ_of_le hm⟩ = g m
        rw [hcast, Fin.snoc_castSucc]
        exact ih m hle
      · have hlast : (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (n + 2)) = Fin.last (n + 1) :=
          Fin.ext hm'
        rw [hlast]
        simp [g, hm']
  refine ⟨g, (seq 0).property.1, fun n i b hb m ↦ ?_⟩
  have hcomp := (seq n).property.2 (Fin.last n) i b hb
  have hm_eval := LinearMap.congr_fun hcomp m
  simp only [Fin.val_last] at hm_eval
  have hsum : ∑ p ∈ antidiagonal n,
      (if hp : p.2 ≤ n then
        θ i p.1 • (ρ b ∘ₗ (seq n).val ⟨p.2, Nat.lt_of_le_of_lt hp (Fin.last n).isLt⟩)
      else 0) =
      ∑ p ∈ antidiagonal n, θ i p.1 • (ρ b ∘ₗ g p.2) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp2 : p.2 ≤ n := Nat.le_of_add_left_le (mem_antidiagonal.mp hp).le
    simp only [hp2, ↓reduceDIte, hg_compat n p.2 hp2]
  rw [hsum] at hm_eval
  simpa [g, ρ, lsmulAlgHom_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply] using hm_eval

end PowerSeriesIntertwiner

/-! ### Part 3: Flatness descent from `PowerSeries k` to `Polynomial k` -/

section PolynomialDescent

private noncomputable def descentSys {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {m d : ℕ} (expJ : Fin m → ℕ) (N : ℕ) (A : Fin m → Matrix (Fin d) (Fin d) k) (t : R) :
    Matrix (Fin d) (Fin d) R →ₗ[R] (Fin m × Fin d × Fin d → R) where
  toFun H p :=
    t ^ expJ p.1 * ((A p.1).map (algebraMap k R) * H) p.2.1 p.2.2 -
      t ^ N * (H * (A p.1).map (algebraMap k R)) p.2.1 p.2.2
  map_add' H₁ H₂ := by
    ext ⟨j, r, s⟩
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Pi.add_apply]
    ring
  map_smul' c H := by
    ext ⟨j, r, s⟩
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      Pi.smul_apply, RingHom.id_apply]
    ring

/-- Given a formal power series matrix `G ∈ M_d(k⟦u⟧)` with constant term `I_d` satisfying
`G * A_j = (1 + u)^{deg j} • (A_j * G)` for finitely many matrices `A_j ∈ M_d(k)`, flatness of
`k⟮u⟯ → k⸨u⸩` and Zariski-density over the infinite field `k⟮u⟯` descend `G` to a polynomial
matrix `H ∈ M_d(k[u])` with `H.det ≠ 0` satisfying
`(1 + u)^{N + deg j} • (A_j * H) = (1 + u)^N • (H * A_j)`. -/
theorem exists_poly_matrix_intertwining_of_powerSeries {k : Type*} [Field k]
    {m d : ℕ} (deg : Fin m → ℤ) (N : ℕ) (hN : ∀ j, (deg j).natAbs ≤ N)
    (A : Fin m → Matrix (Fin d) (Fin d) k)
    (G : Matrix (Fin d) (Fin d) (PowerSeries k))
    (hG0 : G.map PowerSeries.constantCoeff = 1)
    {u : (PowerSeries k)ˣ} (hu : (u : PowerSeries k) = 1 + PowerSeries.X)
    (hG : ∀ j : Fin m,
      G * (A j).map (algebraMap k (PowerSeries k)) =
        ((u ^ deg j : (PowerSeries k)ˣ) : PowerSeries k) •
          ((A j).map (algebraMap k (PowerSeries k)) * G)) :
    ∃ H : Matrix (Fin d) (Fin d) k[X], H.det ≠ 0 ∧
      ∀ j : Fin m,
        ((1 + Polynomial.X : k[X]) ^ (N + deg j).toNat) • ((A j).map Polynomial.C * H) =
          ((1 + Polynomial.X : k[X]) ^ N) • (H * (A j).map Polynomial.C) := by
  classical
  let F := RatFunc k
  let K := LaurentSeries k
  let _ : Algebra F K := RatFunc.liftAlgebra k K
  let _ : Module.Free F K := Module.Free.of_divisionRing F K
  let _ : Module.Flat F K := Module.Flat.of_free
  have algebraMap_ratFunc_laurentSeries (c : k) :
      algebraMap F K (algebraMap k F c) = algebraMap k K c := by
    rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ← RatFunc.coePolynomial_eq_algebraMap,
      ← RatFunc.coe_coe, Polynomial.coe_C, PowerSeries.coe_C, LaurentSeries.algebraMap_apply]
  have algebraMap_powerSeries_laurentSeries (c : k) :
      algebraMap (PowerSeries k) K (algebraMap k (PowerSeries k) c) = algebraMap k K c := by
    rw [LaurentSeries.coe_algebraMap, PowerSeries.algebraMap_eq, PowerSeries.coe_C,
      LaurentSeries.algebraMap_apply]
  have algebraMap_ratFunc_laurentSeries_X :
      algebraMap F K RatFunc.X = algebraMap (PowerSeries k) K PowerSeries.X := by
    rw [RatFunc.coe_X, LaurentSeries.coe_algebraMap, PowerSeries.coe_X]
  have hInfF : Infinite F := by
    have hinj : Function.Injective (fun n : ℕ ↦ algebraMap k[X] F (Polynomial.X ^ n)) := by
      intro a b hab
      have hpoly := IsFractionRing.injective k[X] F hab
      simpa using congrArg Polynomial.natDegree hpoly
    exact Infinite.of_injective _ hinj
  let expJ (j : Fin m) : ℕ := (N + deg j).toNat
  have hexpJ (j : Fin m) : (expJ j : ℤ) = N + deg j := by
    have hle : (0 : ℤ) ≤ N + deg j := by
      have := hN j
      omega
    exact Int.toNat_of_nonneg hle
  let L_F := descentSys expJ N A (1 + (RatFunc.X : F))
  let L_K := descentSys expJ N A (1 + algebraMap F K RatFunc.X)
  let eDom : K ⊗[F] Matrix (Fin d) (Fin d) F ≃ₐ[K] Matrix (Fin d) (Fin d) K :=
    TauCeti.Algebra.matrixBaseChangeAlgEquiv F K (Fin d)
  let eCod : K ⊗[F] (Fin m × Fin d × Fin d → F) ≃ₗ[K] (Fin m × Fin d × Fin d → K) :=
    TensorProduct.piScalarRight F K K (Fin m × Fin d × Fin d)
  have hdiag :
      eCod.toLinearMap.comp (L_F.baseChange K) = L_K.comp eDom.toLinearEquiv.toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.ext fun c H ↦ ?_
    change eCod (c ⊗ₜ[F] L_F H) = L_K (eDom (c ⊗ₜ[F] H))
    rw [TauCeti.Algebra.matrixBaseChangeAlgEquiv_tmul]
    funext ⟨j, r, s⟩
    have hA_map : ((A j).map (algebraMap k F)).map (algebraMap F K) =
        (A j).map (algebraMap k K) := by
      ext r' s'
      simp [algebraMap_ratFunc_laurentSeries]
    simp only [eCod, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
      Algebra.smul_def, L_K, L_F, descentSys, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_mul,
      map_pow, map_add, map_one]
    rw [Algebra.algebraMap_eq_smul_one (R := K) (A := Matrix (Fin d) (Fin d) K), smul_mul_assoc,
      one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul]
    have hmul1 : (((A j).map (algebraMap k F) * H).map (algebraMap F K)) r s =
        ((A j).map (algebraMap k K) * H.map (algebraMap F K)) r s := by
      rw [Matrix.map_mul, hA_map]
    have hmul2 : ((H * (A j).map (algebraMap k F)).map (algebraMap F K)) r s =
        (H.map (algebraMap F K) * (A j).map (algebraMap k K)) r s := by
      rw [Matrix.map_mul, hA_map]
    have hmul1' : (algebraMap F K) (((A j).map (algebraMap k F) * H) r s) =
        ((A j).map (algebraMap k K) * H.map (algebraMap F K)) r s := hmul1
    have hmul2' : (algebraMap F K) ((H * (A j).map (algebraMap k F)) r s) =
        (H.map (algebraMap F K) * (A j).map (algebraMap k K)) r s := hmul2
    rw [hmul1', hmul2']
    ring
  let G_K : Matrix (Fin d) (Fin d) K := G.map (algebraMap (PowerSeries k) K)
  have hG_K_det : G_K.det ≠ 0 := by
    have hdet0 : PowerSeries.constantCoeff G.det = 1 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hG0, Matrix.det_one]
    have hu_det : IsUnit G.det :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hdet0]; exact isUnit_one)
    have hu_detK : IsUnit G_K.det := by
      have hmapdet : algebraMap (PowerSeries k) K G.det = G_K.det := by
        rw [RingHom.map_det, RingHom.mapMatrix_apply]
      rw [← hmapdet]
      exact hu_det.map (algebraMap (PowerSeries k) K)
    exact hu_detK.ne_zero
  have hG_K_ker : L_K G_K = 0 := by
    funext ⟨j, r, s⟩
    have hPS : ((1 + PowerSeries.X : PowerSeries k) ^ expJ j) •
          ((A j).map (algebraMap k (PowerSeries k)) * G) =
        ((1 + PowerSeries.X : PowerSeries k) ^ N) •
          (G * (A j).map (algebraMap k (PowerSeries k))) := by
      have hmul := congrArg (((u ^ (N : ℤ) : (PowerSeries k)ˣ) : PowerSeries k) • ·) (hG j)
      rw [smul_smul, ← Units.val_mul, ← zpow_add, ← hexpJ j, zpow_natCast, zpow_natCast,
        Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hu] at hmul
      exact hmul.symm
    have hK_eq := congrArg (Matrix.map · (algebraMap (PowerSeries k) K)) hPS
    have hA_K : ((A j).map (algebraMap k (PowerSeries k))).map (algebraMap (PowerSeries k) K) =
        (A j).map (algebraMap k K) := by
      ext r' s'
      simp only [Matrix.map_apply, algebraMap_powerSeries_laurentSeries]
    have h1X : algebraMap (PowerSeries k) K (1 + PowerSeries.X) =
        1 + algebraMap F K RatFunc.X := by
      rw [map_add, map_one, algebraMap_ratFunc_laurentSeries_X]
    have hentry := congrArg (fun M ↦ M r s) hK_eq
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, h1X] at hentry
    have hL : (algebraMap (PowerSeries k) K)
          (((A j).map (algebraMap k (PowerSeries k)) * G) r s) =
        ((A j).map (algebraMap k K) * G_K) r s := by
      change (((A j).map (algebraMap k (PowerSeries k)) * G).map
        (algebraMap (PowerSeries k) K)) r s = _
      rw [Matrix.map_mul, hA_K]
    have hR : (algebraMap (PowerSeries k) K)
          ((G * (A j).map (algebraMap k (PowerSeries k))) r s) =
        (G_K * (A j).map (algebraMap k K)) r s := by
      change ((G * (A j).map (algebraMap k (PowerSeries k))).map
        (algebraMap (PowerSeries k) K)) r s = _
      rw [Matrix.map_mul, hA_K]
    rw [hL, hR] at hentry
    exact sub_eq_zero.mpr hentry
  let zG : K ⊗[F] Matrix (Fin d) (Fin d) F := eDom.symm G_K
  have hzG_mem : zG ∈ (LinearMap.ker L_F).baseChange K := by
    rw [← LinearMap.ker_baseChange_eq_baseChange_ker]
    rw [LinearMap.mem_ker]
    apply eCod.injective
    have h1 := LinearMap.congr_fun hdiag zG
    change eCod (L_F.baseChange K zG) = L_K (eDom (eDom.symm G_K)) at h1
    rw [AlgEquiv.apply_symm_apply] at h1
    rw [map_zero]
    exact h1.trans hG_K_ker
  obtain ⟨x, hx⟩ := (LinearMap.ker L_F).toBaseChange_surjective' K hzG_mem
  let r := Module.finrank F (LinearMap.ker L_F)
  let eW : Module.Basis (Fin r) F (LinearMap.ker L_F) := Module.finBasis F (LinearMap.ker L_F)
  let c : Fin r → K := fun l ↦ (eW.baseChange K).repr x l
  let v : Fin r → Matrix (Fin d) (Fin d) F := fun l ↦ (eW l).val
  have hx_sum : x = ∑ l : Fin r, c l • (1 ⊗ₜ[F] eW l) := by
    simpa [c, Module.Basis.baseChange_apply] using ((eW.baseChange K).sum_repr x).symm
  have hzG_sum : zG = ∑ l : Fin r, c l • (1 ⊗ₜ[F] v l) := by
    have hval := hx
    rw [hx_sum] at hval
    simp only [map_sum, map_smul, Submodule.coe_sum, SetLike.val_smul] at hval
    exact hval.symm
  have hG_K_sum : G_K = ∑ l : Fin r, c l • (v l).map (algebraMap F K) := by
    have he := congrArg eDom hzG_sum
    rw [AlgEquiv.apply_symm_apply] at he
    simpa [eDom, map_sum, map_smul, TauCeti.Algebra.matrixBaseChangeAlgEquiv_tmul] using he
  let M_mv : Matrix (Fin d) (Fin d) (MvPolynomial (Fin r) F) :=
    ∑ l : Fin r, (MvPolynomial.X l : MvPolynomial (Fin r) F) • (v l).map MvPolynomial.C
  let Q : MvPolynomial (Fin r) F := M_mv.det
  have hQ_ne : Q ≠ 0 := by
    let φ : MvPolynomial (Fin r) F →+* K := MvPolynomial.eval₂Hom (algebraMap F K) c
    have hM_φ : M_mv.map φ = G_K := by
      rw [hG_K_sum]
      funext i' j'
      simp [M_mv, φ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hQ_φ : φ Q = G_K.det := by
      dsimp only [Q]
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hM_φ]
    intro hQ0
    rw [hQ0, map_zero] at hQ_φ
    exact hG_K_det hQ_φ.symm
  obtain ⟨a, ha⟩ := AlgebraicGeometry.exists_eval_ne_zero_of_mvPoly_ne_zero hQ_ne
  let H_F : Matrix (Fin d) (Fin d) F := ∑ l : Fin r, a l • v l
  have hH_F_det : H_F.det ≠ 0 := by
    let ψ : MvPolynomial (Fin r) F →+* F := MvPolynomial.eval₂Hom (RingHom.id F) a
    have hM_ψ : M_mv.map ψ = H_F := by
      funext i' j'
      simp [M_mv, H_F, ψ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hQ_ψ : ψ Q = H_F.det := by
      dsimp only [Q]
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hM_ψ]
    simpa [ψ, MvPolynomial.eval_eq] using hQ_ψ ▸ ha
  have hH_F_ker : L_F H_F = 0 := by
    have hv_mem : H_F ∈ LinearMap.ker L_F :=
      Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (eW l).property
    exact LinearMap.mem_ker.mp hv_mem
  let D : k[X] := ∏ p : Fin d × Fin d, (H_F p.1 p.2).denom
  have hD_ne : D ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ ↦ RatFunc.denom_ne_zero (H_F p.1 p.2)
  let H_poly : Matrix (Fin d) (Fin d) k[X] :=
    Matrix.of fun i' j' ↦
      (H_F i' j').num * ∏ p ∈ Finset.univ.erase (i', j'), (H_F p.1 p.2).denom
  have hH_poly_map : H_poly.map (algebraMap k[X] F) = algebraMap k[X] F D • H_F := by
    funext i' j'
    have hD_split : D = (H_F i' j').denom *
        ∏ p ∈ Finset.univ.erase (i', j'), (H_F p.1 p.2).denom :=
      (Finset.mul_prod_erase Finset.univ (fun p : Fin d × Fin d ↦ (H_F p.1 p.2).denom)
        (Finset.mem_univ (i', j'))).symm
    have hfrac : algebraMap k[X] F (H_F i' j').num =
        H_F i' j' * algebraMap k[X] F (H_F i' j').denom := by
      have hden_ne : algebraMap k[X] F (H_F i' j').denom ≠ 0 :=
        RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
      exact (div_eq_iff hden_ne).mp (RatFunc.num_div_denom (H_F i' j'))
    simp only [H_poly, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      map_mul, hD_split, hfrac]
    ring
  have hH_poly_det : H_poly.det ≠ 0 := by
    intro hdet0
    have h1 : algebraMap k[X] F H_poly.det = 0 := by rw [hdet0, map_zero]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hH_poly_map, Matrix.det_smul,
      Fintype.card_fin] at h1
    rcases mul_eq_zero.mp h1 with hpow | hdet
    · exact RatFunc.algebraMap_ne_zero hD_ne (eq_zero_of_pow_eq_zero hpow)
    · exact hH_F_det hdet
  refine ⟨H_poly, hH_poly_det, fun j ↦ ?_⟩
  funext r' s'
  apply IsFractionRing.injective k[X] F
  have hLF_entry := congrFun hH_F_ker (j, r', s')
  simp only [L_F, descentSys, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hLF_entry
  have hmap_lhs : algebraMap k[X] F
      (((1 + Polynomial.X : k[X]) ^ expJ j • ((A j).map Polynomial.C * H_poly)) r' s') =
      algebraMap k[X] F D *
        ((1 + RatFunc.X) ^ expJ j * ((A j).map (algebraMap k F) * H_F) r' s') := by
    have hmul : (((A j).map Polynomial.C * H_poly).map (algebraMap k[X] F)) r' s' =
        ((A j).map (algebraMap k F) * (algebraMap k[X] F D • H_F)) r' s' := by
      rw [Matrix.map_mul, hH_poly_map]
      congr 1
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, map_add, map_one]
    change (1 + RatFunc.X) ^ expJ j *
        (((A j).map Polynomial.C * H_poly).map (algebraMap k[X] F)) r' s' = _
    rw [hmul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    ring
  have hmap_rhs : algebraMap k[X] F
      (((1 + Polynomial.X : k[X]) ^ N • (H_poly * (A j).map Polynomial.C)) r' s') =
      algebraMap k[X] F D *
        ((1 + RatFunc.X) ^ N * (H_F * (A j).map (algebraMap k F)) r' s') := by
    have hmul : ((H_poly * (A j).map Polynomial.C).map (algebraMap k[X] F)) r' s' =
        ((algebraMap k[X] F D • H_F) * (A j).map (algebraMap k F)) r' s' := by
      rw [Matrix.map_mul, hH_poly_map]
      congr 2
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, map_add, map_one]
    change (1 + RatFunc.X) ^ N *
        ((H_poly * (A j).map Polynomial.C).map (algebraMap k[X] F)) r' s' = _
    rw [hmul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hmap_lhs, hmap_rhs, ← sub_eq_zero, ← mul_sub, hLF_entry, mul_zero]

end PolynomialDescent

/-! ### Part 4: Main gradability theorem and concrete witness -/

section MainTheorem

/-- **Amiot–Oppermann gradability of rigid modules** (characteristic-free): over an algebraically
closed field `k`, every finitely generated rigid module `M` (`Ext¹_B(M, M) = 0`) over a
finite-dimensional `ℤ`-graded `k`-algebra `B` is gradable. -/
theorem isGradable_of_subsingleton_ext {k : Type u} [Field k] [IsAlgClosed k]
    {B : Type u} [Ring B] [Algebra k B] [FiniteDimensional k B]
    (𝒜 : ℤ → Submodule k B) [GradedAlgebra 𝒜]
    (M : ModuleCat.{u} B) [Module.Finite B M]
    (hExt : Subsingleton (CategoryTheory.Abelian.Ext.{u} M M 1)) :
    PaperLib.GradedModuleCat.IsGradable 𝒜 M := by
  classical
  let _ : Module k M := Module.compHom M (algebraMap k B)
  have _ : IsScalarTower k B M := ⟨fun c b m ↦ by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  have _ : FiniteDimensional k M := Module.Finite.trans B M
  let d : ℕ := Module.finrank k M
  rcases Nat.eq_zero_or_pos d with hd0 | _
  · have : Subsingleton M := Module.finrank_zero_iff.mp hd0
    exact PaperLib.GradedModuleCat.isGradable_of_isZero (ModuleCat.isZero_of_subsingleton M)
  let e : Module.Basis (Fin d) k M := Module.finBasis k M
  let eB : Module.Basis (Fin (Module.finrank k B)) k B := Module.finBasis k B
  let S_idx : Finset (Fin (Module.finrank k B) × ℤ) :=
    Finset.univ.biUnion fun r ↦
      (DirectSum.decompose 𝒜 (eB r)).support.image (fun i ↦ (r, i))
  let m : ℕ := Fintype.card S_idx
  let idxEquiv : Fin m ≃ S_idx := (Fintype.equivFin S_idx).symm
  let deg : Fin m → ℤ := fun j ↦ (idxEquiv j).val.2
  let b : Fin m → B := fun j ↦ (DirectSum.decompose 𝒜 (eB (idxEquiv j).val.1) (deg j) : B)
  have hb_mem (j : Fin m) : b j ∈ 𝒜 (deg j) :=
    (DirectSum.decompose 𝒜 (eB (idxEquiv j).val.1) (deg j)).property
  have hb_span : Submodule.span k (Set.range b) = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← eB.span_eq, Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    rw [← DirectSum.sum_support_decompose 𝒜 (eB r)]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.subset_span ?_
    have hmem : (r, i) ∈ S_idx :=
      Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
    refine ⟨idxEquiv.symm ⟨(r, i), hmem⟩, ?_⟩
    dsimp only [b, deg]
    rw [Equiv.apply_symm_apply]
  have hu_unit : IsUnit (1 + PowerSeries.X : PowerSeries k) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  let u : (PowerSeries k)ˣ := hu_unit.unit
  have hu : (u : PowerSeries k) = 1 + PowerSeries.X := rfl
  obtain ⟨g, hg0, hg⟩ := exists_powerSeries_twist_intertwining 𝒜 M hExt hu
  let ρ : B →ₐ[k] Module.End k M := lsmulAlgHom k M
  let A : Fin m → Matrix (Fin d) (Fin d) k :=
    fun j ↦ LinearMap.toMatrixAlgEquiv e (ρ (b j))
  let G : Matrix (Fin d) (Fin d) (PowerSeries k) :=
    Matrix.of fun r s ↦ PowerSeries.mk fun n ↦ LinearMap.toMatrixAlgEquiv e (g n) r s
  have hG0 : G.map PowerSeries.constantCoeff = 1 := by
    ext r s
    simp [G, hg0, LinearMap.toMatrixAlgEquiv_id]
  have hG : ∀ j : Fin m,
      G * (A j).map (algebraMap k (PowerSeries k)) =
        ((u ^ deg j : (PowerSeries k)ˣ) : PowerSeries k) •
          ((A j).map (algebraMap k (PowerSeries k)) * G) := by
    intro j
    ext r s n
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, G,
      Matrix.of_apply, map_sum, PowerSeries.coeff_mul, PowerSeries.coeff_mk,
      PowerSeries.algebraMap_eq, PowerSeries.coeff_C]
    have hL : ∑ t : Fin d, ∑ p ∈ antidiagonal n,
        LinearMap.toMatrixAlgEquiv e (g p.1) r t *
          (if p.2 = 0 then A j t s else 0) =
        (LinearMap.toMatrixAlgEquiv e (g n) * A j) r s := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_eq_single (n, 0)]
      · simp
      · rintro ⟨p1, p2⟩ hp hne
        have hp2 : p2 ≠ 0 := fun h0 ↦ hne (by
          have := mem_antidiagonal.mp hp
          ext <;> simp_all)
        simp [hp2]
      · intro hmem; exact (hmem (mem_antidiagonal.mpr (add_zero n))).elim
    have hR : ∑ p ∈ antidiagonal n,
          PowerSeries.coeff p.1 ((u ^ deg j : (PowerSeries k)ˣ) : PowerSeries k) *
            ∑ t : Fin d, ∑ q ∈ antidiagonal p.2,
              (if q.1 = 0 then A j r t else 0) * LinearMap.toMatrixAlgEquiv e (g q.2) t s =
        ∑ p ∈ antidiagonal n,
          PowerSeries.coeff p.1 ((u ^ deg j : (PowerSeries k)ˣ) : PowerSeries k) *
            (A j * LinearMap.toMatrixAlgEquiv e (g p.2)) r s := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      congr 1
      rw [Matrix.mul_apply]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single (0, p.2)]
      · simp
      · rintro ⟨q1, q2⟩ hq hne
        have hq1 : q1 ≠ 0 := fun h0 ↦ hne (by
          have := mem_antidiagonal.mp hq
          ext <;> simp_all)
        simp [hq1]
      · intro hmem; exact (hmem (mem_antidiagonal.mpr (zero_add p.2))).elim
    rw [hL, hR]
    have hcomp : g n ∘ₗ ρ (b j) = ∑ p ∈ antidiagonal n,
        PowerSeries.coeff p.1 ((u ^ deg j : (PowerSeries k)ˣ) : PowerSeries k) •
          (ρ (b j) ∘ₗ g p.2) := by
      ext x
      simpa [ρ, lsmulAlgHom_apply, LinearMap.comp_apply, LinearMap.sum_apply,
        LinearMap.smul_apply] using hg n (deg j) (b j) (hb_mem j) x
    have hmat := congrArg (LinearMap.toMatrixAlgEquiv e) hcomp
    rw [LinearMap.toMatrixAlgEquiv_comp, map_sum] at hmat
    simp only [map_smul, LinearMap.toMatrixAlgEquiv_comp] at hmat
    have hent := congrArg (fun M' : Matrix (Fin d) (Fin d) k ↦ M' r s) hmat
    simpa [A, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hent
  let N : ℕ := Finset.univ.sup fun j : Fin m ↦ (deg j).natAbs
  have hN (j : Fin m) : (deg j).natAbs ≤ N :=
    Finset.le_sup (f := fun j : Fin m ↦ (deg j).natAbs) (Finset.mem_univ j)
  obtain ⟨H, hH_det, hH⟩ := exists_poly_matrix_intertwining_of_powerSeries deg N hN A G hG0 hu hG
  let bad : Finset k := insert (-1 : k) H.det.roots.toFinset
  have hinf_good : {α : k | α ∉ bad}.Infinite :=
    Set.Infinite.mono (s := Set.univ \ (bad : Set k)) (fun _ h ↦ h.2)
      (Set.infinite_univ.sdiff bad.finite_toSet)
  let mkUnit : ∀ α : k, α ∉ bad → kˣ := fun α hα ↦
    Units.mk0 (1 + α) fun h0 ↦ hα (by
      rw [show α = -1 from eq_neg_of_add_eq_zero_right h0]
      exact Finset.mem_insert_self (-1) _)
  have hmk_inj : Set.InjOn (fun α : {α : k // α ∉ bad} ↦ mkUnit α.val α.property) Set.univ := by
    rintro ⟨α₁, h₁⟩ _ ⟨α₂, h₂⟩ _ h
    have hv := congrArg Units.val h
    simp only [mkUnit, Units.val_mk0] at hv
    exact Subtype.ext (add_left_cancel hv)
  have hinf_twists :
      {s : kˣ | Nonempty ((PaperLib.GradedModuleCat.twistFunctor 𝒜 s).obj M ≅ M)}.Infinite := by
    have himg : ((fun α : {α : k // α ∉ bad} ↦ mkUnit α.val α.property) '' Set.univ).Infinite :=
      (Set.infinite_univ_iff.mpr (Set.infinite_coe_iff.mpr hinf_good)).image hmk_inj
    refine himg.mono ?_
    rintro _ ⟨⟨α, hα⟩, -, rfl⟩
    let s := mkUnit α hα
    have hs_val : (s : k) = 1 + α := rfl
    have hdet_α : H.det.eval α ≠ 0 := by
      intro hev
      apply hα
      exact Finset.mem_insert_of_mem
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hH_det).mpr hev))
    let evα : k[X] →+* k := Polynomial.evalRingHom α
    let H_α : Matrix (Fin d) (Fin d) k := H.map evα
    have hH_α_det : H_α.det ≠ 0 := by
      have hdet_map : evα H.det = H_α.det := by
        rw [RingHom.map_det, RingHom.mapMatrix_apply]
      simpa [evα, Polynomial.coe_evalRingHom, ← hdet_map] using hdet_α
    have hH_α_unit : IsUnit H_α := (Matrix.isUnit_iff_isUnit_det H_α).mpr (Ne.isUnit hH_α_det)
    let φ : Module.End k M := Matrix.toLinAlgEquiv e H_α
    have hφ_unit : IsUnit φ := by
      rw [← LinearMap.isUnit_toMatrix_iff (v₁ := e)]
      simpa [φ] using hH_α_unit
    let φ_eq : M ≃ₗ[k] M := LinearEquiv.ofBijective φ ((Module.End.isUnit_iff φ).mp hφ_unit)
    have hconj_j (j : Fin m) :
        ((s ^ deg j : kˣ) : k) • (A j * H_α) = H_α * A j := by
      have hev := congrArg (fun M' : Matrix (Fin d) (Fin d) k[X] ↦ M'.map evα) (hH j)
      have hA_α : ((A j).map Polynomial.C).map evα = A j := by
        ext r' s'
        simp [evα, Polynomial.coe_evalRingHom]
      rw [Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_smul' _ _ _ (map_mul _),
        Matrix.map_mul, Matrix.map_mul, hA_α] at hev
      simp only [evα, Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_X] at hev
      have hpow : (1 + α) ^ (N + deg j).toNat = (1 + α) ^ N * ((s ^ deg j : kˣ) : k) := by
        have hle : (0 : ℤ) ≤ N + deg j := by have := hN j; omega
        rw [← hs_val, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
          ← zpow_natCast, ← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg hle]
      rw [hpow, mul_smul] at hev
      exact smul_right_injective _ (pow_ne_zero N s.ne_zero) hev
    have hlin_j (j : Fin m) (x : M) :
        φ (b j • x) = PaperLib.GradedModuleCat.gradingAut 𝒜 s (b j) • φ x := by
      have hmap := congrArg (Matrix.toLinAlgEquiv e) (hconj_j j)
      rw [map_smul, Matrix.toLinAlgEquiv_mul, Matrix.toLinAlgEquiv_mul,
        show Matrix.toLinAlgEquiv e (A j) = ρ (b j) from by simp [A],
        show Matrix.toLinAlgEquiv e H_α = φ from rfl] at hmap
      have hx := LinearMap.congr_fun hmap x
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, ρ, lsmulAlgHom_apply] at hx
      rw [PaperLib.GradedModuleCat.gradingAut_apply_of_mem 𝒜 (hb_mem j) s, Units.smul_def,
        smul_assoc, ← hx]
    have hlin_all (a : B) (x : M) :
        φ (a • x) = PaperLib.GradedModuleCat.gradingAut 𝒜 s a • φ x := by
      have ha : a ∈ Submodule.span k (Set.range b) := hb_span ▸ Submodule.mem_top
      induction ha using Submodule.span_induction with
      | mem _ hmem =>
        obtain ⟨j, rfl⟩ := hmem
        exact hlin_j j x
      | zero => simp
      | add a₁ a₂ _ _ ih₁ ih₂ => simp [add_smul, map_add, ih₁, ih₂]
      | smul r a' _ ih =>
        rw [smul_assoc, φ.map_smul, map_smul (PaperLib.GradedModuleCat.gradingAut 𝒜 s),
          smul_assoc, ih]
    let eB_iso :
        (M : Type u) ≃ₗ[B] ((PaperLib.GradedModuleCat.twistFunctor 𝒜 s).obj M : Type u) :=
      { toFun := fun x ↦ φ x
        invFun := fun y ↦ φ_eq.symm y
        left_inv := φ_eq.left_inv
        right_inv := φ_eq.right_inv
        map_add' := φ.map_add
        map_smul' := fun a x ↦ by
          change φ (a • x) =
            a • (show (PaperLib.GradedModuleCat.twistFunctor 𝒜 s).obj M from φ x)
          rw [PaperLib.GradedModuleCat.twistFunctor_smul_def]
          exact hlin_all a x }
    exact ⟨eB_iso.symm.toModuleIso⟩
  exact (PaperLib.GradedModuleCat.isGradable_iff 𝒜 M).mpr
    (PaperLib.GradedModuleCat.exists_gradedModule_of_infinite_twist_iso 𝒜 M hinf_twists)

/-- Unfolded existential form of `PaperLib.GradedAlgebra.isGradable_of_subsingleton_ext`:
a rigid finite module `M` over a finite-dimensional `ℤ`-graded algebra `B` over an algebraically
closed field `k` is isomorphic to `toModuleCat.obj X` for a finitely generated graded module `X`.
-/
theorem exists_gradedModule_of_subsingleton_ext {k : Type u} [Field k] [IsAlgClosed k]
    {B : Type u} [Ring B] [Algebra k B] [FiniteDimensional k B]
    (𝒜 : ℤ → Submodule k B) [GradedAlgebra 𝒜]
    (M : ModuleCat.{u} B) [Module.Finite B M]
    (hExt : Subsingleton (CategoryTheory.Abelian.Ext.{u} M M 1)) :
    ∃ X : TauCeti.GradedModuleCat.{u} 𝒜,
      Module.Finite B X ∧ Nonempty (TauCeti.GradedModuleCat.toModuleCat.obj X ≅ M) :=
  (PaperLib.GradedModuleCat.isGradable_iff 𝒜 M).mp (isGradable_of_subsingleton_ext 𝒜 M hExt)

/-- Concrete `[Nontrivial]` witness over `DualNumber (AlgebraicClosure ℚ)` (`k[ε]/(ε²)` with
`deg 1 = 0`, `deg ε = 2`): `gradingAut` acts nontrivially, the regular module `M = Λ` is rigid
(`Subsingleton (Ext¹(M, M))`), and `isGradable_of_subsingleton_ext` yields gradability. -/
private theorem rigid_dualNumber_gradable_witness :
    let k := AlgebraicClosure ℚ
    let Λ := DualNumber k
    let 𝒜 := TauCeti.dualNumberIntegerGrade k
    let M : ModuleCat.{0} Λ := ModuleCat.of Λ Λ
    let _ : GradedAlgebra 𝒜 := TauCeti.dualNumberIntegerGradedAlgebra k
    Nontrivial M ∧ (∃ s : kˣ, PaperLib.GradedModuleCat.gradingAut 𝒜 s ≠ AlgEquiv.refl) ∧
      Subsingleton (CategoryTheory.Abelian.Ext.{0} M M 1) ∧
      PaperLib.GradedModuleCat.IsGradable 𝒜 M := by
  intro k Λ 𝒜 M _
  have hProj : Projective M := inferInstance
  have hExt : Subsingleton (CategoryTheory.Abelian.Ext.{0} M M 1) :=
    CategoryTheory.Abelian.Ext.subsingleton_of_projective M M 0
  have haut : ∃ s : kˣ, PaperLib.GradedModuleCat.gradingAut 𝒜 s ≠ AlgEquiv.refl := by
    refine ⟨Units.mk0 2 two_ne_zero, fun h ↦ ?_⟩
    have hsnd := congrArg TrivSqZeroExt.snd (AlgEquiv.congr_fun h DualNumber.eps)
    rw [PaperLib.GradedModuleCat.gradingAut_apply_of_mem 𝒜
      (TauCeti.eps_mem_dualNumberIntegerGrade_two k) _, AlgEquiv.coe_refl, id_eq] at hsnd
    simp only [Units.smul_def, zpow_two, DualNumber.snd_eps, TrivSqZeroExt.snd_smul, smul_eq_mul,
      mul_one] at hsnd
    norm_num [Units.val_mk0] at hsnd
  exact ⟨inferInstanceAs (Nontrivial Λ), haut, hExt, isGradable_of_subsingleton_ext 𝒜 M hExt⟩

end MainTheorem

end PaperLib.GradedAlgebra
