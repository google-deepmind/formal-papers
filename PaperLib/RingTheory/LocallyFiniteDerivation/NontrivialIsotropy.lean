module

public import PaperLib.RingTheory.LocallyFiniteDerivation.Basic
public import PaperLib.RingTheory.LocallyFiniteDerivation.Isotropy

import PaperLib.RingTheory.LocallyFiniteDerivation.Jordan
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.RingTheory.Derivation.TaylorExp

/-!
# Taylor Exponentials, Eigenspace Characters, and Nontrivial Isotropy

This module constructs:
1. **`Derivation.taylorExpAlgEquiv`**: the Taylor exponential of a locally nilpotent derivation on a
   commutative `ℚ`-algebra `A`, bundled as a unipotent `R`-algebra automorphism preserving
   centralizer/isotropy symmetry.
2. **`Derivation.eigenspaceScaleAlgEquiv`**: `K`-algebra automorphisms induced by multiplicative
   characters `χ : M → Kˣ` on a derivation `D` whose `M`-indexed eigenspaces span `A`, lying
   automatically in `D.isotropySubgroup`.
3. **`Derivation.exists_ne_one_mem_isotropySubgroup_of_finiteType`**: every nonzero locally finite
   derivation on a finitely generated commutative algebra over an algebraically closed field of
   characteristic zero has a nontrivial isotropy subgroup.

## Main declarations

- `Derivation.taylorExpAlgEquiv`, `Derivation.taylorExpAlgEquiv_apply_eq_sum`,
  `Derivation.taylorExpAlgEquiv_apply_eq_zero`, `Derivation.isUnipotent_taylorExpAlgEquiv`,
  `Derivation.mem_isotropySubgroup_taylorExpAlgEquiv`.
- `Derivation.eigenspaceScaleAlgEquiv`, `Derivation.eigenspaceScaleAlgEquiv_apply_of_mem`,
  `Derivation.eigenspaceScaleAlgEquiv_mem_isotropySubgroup`.
- `Derivation.exists_ne_one_mem_isotropySubgroup_of_finiteType`.

## References

* Luis Cid, Marcelo Veloso, *On isotropy group of locally finite derivations on
  $\mathbb{K}[X,Y]$*, arXiv:2603.23709 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped DirectSum

namespace Derivation

/-! ### 1. Taylor exponential automorphisms of locally nilpotent derivations -/

section TaylorExpAlgEquiv

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra ℚ A]

/-- The Taylor exponential `exp(D) = ∑_{n ≥ 0} (1/n!) D^n` of a locally nilpotent derivation `D`
over a `ℚ`-algebra `A`, bundled as an `R`-algebra automorphism of `A`. -/
noncomputable def taylorExpAlgEquiv (D : Derivation R A A) (hD : D.IsLocallyNilpotent) :
    A ≃ₐ[R] A :=
  let hD' : ∀ a : A, ∃ n : ℕ, D^[n] a = 0 := hD
  let hneg' : ∀ a : A, ∃ n : ℕ, (-D)^[n] a = 0 := fun a ↦ by
    obtain ⟨n, hn⟩ := hD a
    have hiter : ∀ (m : ℕ) (x : A), (⇑(-D))^[m] x = ((-D.toLinearMap) ^ m) x := fun m x ↦ by
      induction m generalizing x with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, pow_succ', mul_apply_eq_comp]
        rfl
    refine ⟨n, ?_⟩
    rw [hiter n a, Module.End.neg_pow_apply_eq_zero_iff D.toLinearMap n a,
      _root_.pow_apply_eq_iterate]
    exact hn
  let f := D.taylorExp hD'
  let g := (-D).taylorExp hneg'
  AlgEquiv.ofAlgHom f g
    (AlgHom.ext fun a ↦ by
      have hD_end : ∀ b : A, ∃ n : ℕ, (D.toLinearMap ^ n) b = 0 := fun b ↦
        (hD' b).imp fun _ hn ↦ by rwa [_root_.pow_apply_eq_iterate, coeFn_coe]
      have hneg_end : ∀ b : A, ∃ n : ℕ, ((-D.toLinearMap) ^ n) b = 0 := fun b ↦
        (hneg' b).imp fun n hn ↦ by
          have hcoe : ⇑(-D.toLinearMap) = ⇑(-D) := rfl
          rwa [_root_.pow_apply_eq_iterate, hcoe]
      change f (g a) = a
      rw [taylorExp_apply_eq_locallyNilpotentExp (-D) hneg' a,
        taylorExp_apply_eq_locallyNilpotentExp D hD']
      have hlin : (Module.End.locallyNilpotentExp D.toLinearMap hD_end).symm =
          (Module.End.locallyNilpotentExp (-D.toLinearMap) hneg_end) :=
        Module.End.locallyNilpotentExp_symm D.toLinearMap hD_end
      change (Module.End.locallyNilpotentExp D.toLinearMap hD_end)
        ((Module.End.locallyNilpotentExp (-D.toLinearMap) hneg_end) a) = a
      rw [← hlin]
      exact (Module.End.locallyNilpotentExp D.toLinearMap hD_end).apply_symm_apply a)
    (AlgHom.ext fun a ↦ by
      have hD_end : ∀ b : A, ∃ n : ℕ, (D.toLinearMap ^ n) b = 0 := fun b ↦
        (hD' b).imp fun _ hn ↦ by rwa [_root_.pow_apply_eq_iterate, coeFn_coe]
      have hneg_end : ∀ b : A, ∃ n : ℕ, ((-D.toLinearMap) ^ n) b = 0 := fun b ↦
        (hneg' b).imp fun n hn ↦ by
          have hcoe : ⇑(-D.toLinearMap) = ⇑(-D) := rfl
          rwa [_root_.pow_apply_eq_iterate, hcoe]
      change g (f a) = a
      rw [taylorExp_apply_eq_locallyNilpotentExp D hD' a,
        taylorExp_apply_eq_locallyNilpotentExp (-D) hneg']
      have hlin : (Module.End.locallyNilpotentExp D.toLinearMap hD_end).symm =
          (Module.End.locallyNilpotentExp (-D.toLinearMap) hneg_end) :=
        Module.End.locallyNilpotentExp_symm D.toLinearMap hD_end
      change (Module.End.locallyNilpotentExp (-D.toLinearMap) hneg_end)
        ((Module.End.locallyNilpotentExp D.toLinearMap hD_end) a) = a
      rw [← hlin]
      exact (Module.End.locallyNilpotentExp D.toLinearMap hD_end).symm_apply_apply a)

theorem taylorExpAlgEquiv_apply_eq_sum {D : Derivation R A A} (hD : D.IsLocallyNilpotent)
    {a : A} {n : ℕ} (hn : (⇑D)^[n] a = 0) :
    D.taylorExpAlgEquiv hD a = ∑ i ∈ Finset.range n, (i.factorial : ℚ)⁻¹ • (⇑D)^[i] a :=
  D.taylorExp_apply_eq_sum hD hn

theorem taylorExpAlgEquiv_apply_eq_zero {D : Derivation R A A} (hD : D.IsLocallyNilpotent)
    {a : A} (ha : D a = 0) : D.taylorExpAlgEquiv hD a = a :=
  D.taylorExp_apply_of_apply_eq_zero hD ha

/-- Every Taylor exponential `D.taylorExpAlgEquiv hD` is unipotent. -/
theorem isUnipotent_taylorExpAlgEquiv {D : Derivation R A A} (hD : D.IsLocallyNilpotent) :
    (D.taylorExpAlgEquiv hD).IsUnipotent := by
  intro a
  obtain ⟨n, hn⟩ := hD a
  refine ⟨n, ?_⟩
  induction n generalizing a with
  | zero =>
    change a = 0 at hn
    simp [hn]
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp]
    have hdiff : ((D.taylorExpAlgEquiv hD).toLinearMap - LinearMap.id : Module.End R A) a =
        ∑ i ∈ Finset.range n, ((i + 1).factorial : ℚ)⁻¹ • (⇑D)^[i + 1] a := by
      rw [LinearMap.sub_apply, LinearMap.id_apply, AlgEquiv.toLinearMap_apply,
        taylorExpAlgEquiv_apply_eq_sum hD hn, Finset.sum_range_succ']
      simp [add_sub_cancel_right]
    rw [hdiff, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_rat_smul, ih ((⇑D)^[i + 1] a) ?_, smul_zero]
    rw [← Function.iterate_add_apply]
    have hge : n + 1 ≤ n + (i + 1) := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge
    rw [hk, Nat.add_comm (n + 1), Function.iterate_add_apply, hn, iterate_map_zero]

/-- If a locally nilpotent derivation `D'` commutes with `D`, then `D'.taylorExpAlgEquiv hD'`
belongs to `D.isotropySubgroup`. -/
theorem mem_isotropySubgroup_taylorExpAlgEquiv {D' D : Derivation R A A}
    (hD' : D'.IsLocallyNilpotent) (hcomm : ⁅D', D⁆ = 0) :
    D'.taylorExpAlgEquiv hD' ∈ D.isotropySubgroup := by
  rw [mem_isotropySubgroup_iff_commute]
  intro a
  have hD_comm : ∀ x : A, D (D' x) = D' (D x) := fun x ↦ by
    have h := congrFun (congrArg DFunLike.coe hcomm) x
    rw [commutator_apply, zero_apply, sub_eq_zero] at h
    exact h.symm
  change (D'.taylorExp hD') (D a) = D ((D'.taylorExp hD') a)
  exact (Derivation.map_taylorExp D' hD' D' hD' D.toLinearMap.toAddMonoidHom hD_comm a).symm

end TaylorExpAlgEquiv

/-! ### 2. Eigenspace character scaling automorphisms -/

section EigenspaceScale

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Given a derivation `D` whose eigenspaces for eigenvalues in `M : AddSubgroup K` span `A` and
a group homomorphism `χ : M → Kˣ` (written additively on `M`), scaling each `μ`-eigenspace by
`χ μ` defines a `K`-algebra automorphism of `A` lying in `D.isotropySubgroup`. -/
noncomputable def eigenspaceScaleAlgEquiv (D : Derivation K A A) (M : AddSubgroup K)
    (hspan : ⨆ μ : M, Module.End.eigenspace D.toLinearMap (μ : K) = ⊤)
    (χ : M → Kˣ) (h0 : χ 0 = 1) (hadd : ∀ μ ν : M, χ (μ + ν) = χ μ * χ ν) :
    A ≃ₐ[K] A := by
  classical
  let E : M → Submodule K A := fun μ ↦ Module.End.eigenspace D.toLinearMap (μ : K)
  have hind : iSupIndep E :=
    (Module.End.eigenspaces_iSupIndep D.toLinearMap).comp Subtype.val_injective
  have hInt : DirectSum.IsInternal E :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind hspan
  let e : (⨁ μ : M, E μ) ≃ₗ[K] A := LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hInt
  let mkScale : (M → Kˣ) → (A →ₗ[K] A) := fun ψ ↦
    (DirectSum.toModule K M A fun μ ↦ (ψ μ : K) • (E μ).subtype).comp e.symm.toLinearMap
  have hmk_eig : ∀ (ψ : M → Kˣ) (μ : M) {u : A} (hu : u ∈ E μ),
      mkScale ψ u = (ψ μ : K) • u := fun ψ μ u hu ↦ by
    change DirectSum.toModule K M A (fun ν ↦ (ψ ν : K) • (E ν).subtype) (e.symm u) = _
    have heq : e (DirectSum.lof K M (fun ν ↦ E ν) μ ⟨u, hu⟩) = u := by
      change DirectSum.coeLinearMap E (DirectSum.lof K M (fun ν ↦ E ν) μ ⟨u, hu⟩) = u
      simp
    rw [← heq, e.symm_apply_apply, DirectSum.toModule_lof, LinearMap.smul_apply,
      Submodule.coe_subtype, heq]
  let toAlgHom : ∀ ψ : M → Kˣ, ψ 0 = 1 →
      (∀ μ ν : M, ψ (μ + ν) = ψ μ * ψ ν) → A →ₐ[K] A := fun ψ ψ0 ψadd ↦
    { toFun := mkScale ψ
      map_zero' := map_zero _
      map_add' := map_add _
      map_one' := by
        have h1 : (1 : A) ∈ E 0 := by
          rw [Module.End.mem_eigenspace_iff]
          change D 1 = (0 : K) • 1
          rw [D.map_one_eq_zero, zero_smul]
        rw [hmk_eig ψ 0 h1, ψ0, Units.val_one, one_smul]
      map_mul' := fun a b ↦ by
        have ha : a ∈ ⨆ μ : M, E μ := by rw [hspan]; exact Submodule.mem_top
        have hb : b ∈ ⨆ ν : M, E ν := by rw [hspan]; exact Submodule.mem_top
        refine Submodule.iSup_induction (p := E)
          (motive := fun x ↦ mkScale ψ (x * b) = mkScale ψ x * mkScale ψ b)
          ha (fun μ u hu ↦ ?_) (by simp [zero_mul, map_zero]) (fun _ _ h1 h2 ↦ by
            rw [add_mul, map_add, map_add, h1, h2, add_mul])
        refine Submodule.iSup_induction (p := E)
          (motive := fun y ↦ mkScale ψ (u * y) = mkScale ψ u * mkScale ψ y)
          hb (fun ν v hv ↦ ?_) (by simp [mul_zero, map_zero]) (fun _ _ h1 h2 ↦ by
            rw [mul_add, map_add, map_add, h1, h2, mul_add])
        have huv : u * v ∈ E (μ + ν) := by
          rw [Module.End.mem_eigenspace_iff] at hu hv ⊢
          have hu' : D u = (μ : K) • u := hu
          have hv' : D v = (ν : K) • v := hv
          change D (u * v) = ((μ + ν : M) : K) • (u * v)
          rw [AddSubgroup.coe_add, D.leibniz, hu', hv', smul_eq_mul, smul_eq_mul,
            Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_add]
          ring
        rw [hmk_eig ψ (μ + ν) huv, hmk_eig ψ μ hu, hmk_eig ψ ν hv, ψadd μ ν, Units.val_mul,
          smul_mul_smul_comm]
      commutes' := fun r ↦ by
        have hr : algebraMap K A r ∈ E 0 := by
          rw [Module.End.mem_eigenspace_iff]
          change D (algebraMap K A r) = (0 : K) • algebraMap K A r
          rw [D.map_algebraMap, zero_smul]
        change mkScale ψ (algebraMap K A r) = algebraMap K A r
        rw [hmk_eig ψ 0 hr, ψ0, Units.val_one, one_smul] }
  let fwd := toAlgHom χ h0 hadd
  let inv := toAlgHom (fun μ ↦ (χ μ)⁻¹) (by rw [h0, inv_one])
    (fun μ ν ↦ by rw [hadd, mul_inv, mul_comm])
  exact AlgEquiv.ofAlgHom fwd inv
    (AlgHom.ext fun a ↦ by
      have ha : a ∈ ⨆ μ : M, E μ := by rw [hspan]; exact Submodule.mem_top
      refine Submodule.iSup_induction (p := E)
        (motive := fun x ↦ fwd (inv x) = x) ha (fun μ u hu ↦ ?_) (by simp)
        (fun _ _ h1 h2 ↦ by rw [map_add, map_add, h1, h2])
      change mkScale χ (mkScale (fun ν ↦ (χ ν)⁻¹) u) = u
      rw [hmk_eig (fun ν ↦ (χ ν)⁻¹) μ hu, LinearMap.map_smul, hmk_eig χ μ hu, smul_smul,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul])
    (AlgHom.ext fun a ↦ by
      have ha : a ∈ ⨆ μ : M, E μ := by rw [hspan]; exact Submodule.mem_top
      refine Submodule.iSup_induction (p := E)
        (motive := fun x ↦ inv (fwd x) = x) ha (fun μ u hu ↦ ?_) (by simp)
        (fun _ _ h1 h2 ↦ by rw [map_add, map_add, h1, h2])
      change mkScale (fun ν ↦ (χ ν)⁻¹) (mkScale χ u) = u
      rw [hmk_eig χ μ hu, LinearMap.map_smul, hmk_eig (fun ν ↦ (χ ν)⁻¹) μ hu, smul_smul,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul])

theorem eigenspaceScaleAlgEquiv_apply_of_mem (D : Derivation K A A) (M : AddSubgroup K)
    (hspan : ⨆ μ : M, Module.End.eigenspace D.toLinearMap (μ : K) = ⊤)
    (χ : M → Kˣ) (h0 : χ 0 = 1) (hadd : ∀ μ ν : M, χ (μ + ν) = χ μ * χ ν)
    (μ : M) {u : A} (hu : u ∈ Module.End.eigenspace D.toLinearMap (μ : K)) :
    D.eigenspaceScaleAlgEquiv M hspan χ h0 hadd u = (χ μ : K) • u := by
  classical
  let E : M → Submodule K A := fun ν ↦ Module.End.eigenspace D.toLinearMap (ν : K)
  have hind : iSupIndep E :=
    (Module.End.eigenspaces_iSupIndep D.toLinearMap).comp Subtype.val_injective
  have hInt : DirectSum.IsInternal E :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind hspan
  let e : (⨁ ν : M, E ν) ≃ₗ[K] A := LinearEquiv.ofBijective (DirectSum.coeLinearMap E) hInt
  have heq : e (DirectSum.lof K M (fun ν ↦ E ν) μ ⟨u, hu⟩) = u := by
    change DirectSum.coeLinearMap E (DirectSum.lof K M (fun ν ↦ E ν) μ ⟨u, hu⟩) = u; simp
  change DirectSum.toModule K M A (fun ν ↦ (χ ν : K) • (E ν).subtype) (e.symm u) = _
  rw [← heq, e.symm_apply_apply, DirectSum.toModule_lof, LinearMap.smul_apply,
    Submodule.coe_subtype, heq]

theorem eigenspaceScaleAlgEquiv_mem_isotropySubgroup (D : Derivation K A A) (M : AddSubgroup K)
    (hspan : ⨆ μ : M, Module.End.eigenspace D.toLinearMap (μ : K) = ⊤)
    (χ : M → Kˣ) (h0 : χ 0 = 1) (hadd : ∀ μ ν : M, χ (μ + ν) = χ μ * χ ν) :
    D.eigenspaceScaleAlgEquiv M hspan χ h0 hadd ∈ D.isotropySubgroup := by
  rw [mem_isotropySubgroup_iff_commute]
  intro a
  have ha : a ∈ ⨆ μ : M, Module.End.eigenspace D.toLinearMap (μ : K) := by
    rw [hspan]; exact Submodule.mem_top
  refine Submodule.iSup_induction (p := fun μ : M ↦ Module.End.eigenspace D.toLinearMap (μ : K))
    (motive := fun x ↦ D.eigenspaceScaleAlgEquiv M hspan χ h0 hadd (D x) =
      D (D.eigenspaceScaleAlgEquiv M hspan χ h0 hadd x))
    ha (fun μ u hu ↦ ?_) (by simp) (fun _ _ h1 h2 ↦ by
      rw [map_add, map_add, map_add, map_add, h1, h2])
  have hu' : D u = (μ : K) • u := Module.End.mem_eigenspace_iff.mp hu
  rw [eigenspaceScaleAlgEquiv_apply_of_mem D M hspan χ h0 hadd μ hu, hu',
    ← AlgEquiv.toLinearMap_apply, LinearMap.map_smul, AlgEquiv.toLinearMap_apply, D.map_smul,
    eigenspaceScaleAlgEquiv_apply_of_mem D M hspan χ h0 hadd μ hu, hu', smul_comm]

end EigenspaceScale

/-! ### 3. Nontriviality of isotropy for nonzero locally finite derivations -/

section NontrivialIsotropy

variable {K A : Type*} [Field K] [IsAlgClosed K] [CharZero K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]

/-- **Nontriviality of the isotropy subgroup**: Every nonzero locally finite `K`-derivation on an
affine `K`-algebra over an algebraically closed field `K` of characteristic zero admits a
non-identity `K`-algebra automorphism commuting with it. -/
theorem exists_ne_one_mem_isotropySubgroup_of_finiteType (D : Derivation K A A)
    (hD : D.IsLocallyFinite) (hD0 : D ≠ 0) :
    ∃ φ ∈ D.isotropySubgroup, φ ≠ 1 := by
  classical
  let Ds := D.lfSemisimplePart hD
  let Dn := D.lfNilpotentPart hD
  by_cases hDn0 : Dn = 0
  · have hDs_eq : Ds = D := by
      have h := D.lfSemisimplePart_add_lfNilpotentPart hD
      change Ds + Dn = D at h
      rwa [hDn0, add_zero] at h
    have hDs_ss : D.IsSemisimple := hDs_eq ▸ D.isSemisimple_lfSemisimplePart_of_isAlgClosed hD
    obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := K) (A := A)
    have hfin : ∀ x ∈ S, ∃ s : Finset K,
        x ∈ ⨆ μ ∈ s, Module.End.eigenspace D.toLinearMap μ := fun x _ ↦ by
      have hx : x ∈ ⨆ μ : K, Module.End.eigenspace D.toLinearMap μ := by
        rw [(isSemisimple_iff D).mp hDs_ss]; exact Submodule.mem_top
      refine Submodule.iSup_induction (p := fun μ : K ↦ Module.End.eigenspace D.toLinearMap μ)
        (motive := fun y ↦ ∃ s : Finset K, y ∈ ⨆ μ ∈ s, Module.End.eigenspace D.toLinearMap μ)
        hx (fun μ z hz ↦ ⟨{μ}, Submodule.mem_iSup_of_mem μ
          (Submodule.mem_iSup_of_mem (Finset.mem_singleton_self μ) hz)⟩)
        ⟨∅, Submodule.zero_mem _⟩ ?_
      rintro _ _ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
      have hle₁ : (⨆ μ ∈ s₁, Module.End.eigenspace D.toLinearMap μ) ≤
          ⨆ μ ∈ s₁ ∪ s₂, Module.End.eigenspace D.toLinearMap μ :=
        iSup₂_le fun μ hμ ↦ le_iSup₂_of_le μ (Finset.mem_union_left s₂ hμ) le_rfl
      have hle₂ : (⨆ μ ∈ s₂, Module.End.eigenspace D.toLinearMap μ) ≤
          ⨆ μ ∈ s₁ ∪ s₂, Module.End.eigenspace D.toLinearMap μ :=
        iSup₂_le fun μ hμ ↦ le_iSup₂_of_le μ (Finset.mem_union_right s₁ hμ) le_rfl
      exact ⟨s₁ ∪ s₂, Submodule.add_mem _ (hle₁ hs₁) (hle₂ hs₂)⟩
    choose s_of hs_of using hfin
    let Λ₀ : Finset K := S.attach.biUnion fun x ↦ s_of x.val x.property
    let Msub : Submodule ℤ K := Submodule.span ℤ (Λ₀ : Set K)
    let M : AddSubgroup K := Msub.toAddSubgroup
    have hM_span : ⨆ μ : M, Module.End.eigenspace D.toLinearMap (μ : K) = ⊤ := by
      let Alg : Subalgebra K A :=
        { carrier := (⨆ μ : M, Module.End.eigenspace D.toLinearMap (μ : K) : Submodule K A)
          mul_mem' := fun {a b} ha hb ↦ by
            refine Submodule.iSup_induction
              (p := fun μ : M ↦ Module.End.eigenspace D.toLinearMap (μ : K))
              (motive := fun x ↦ x * b ∈ ⨆ μ : M, Module.End.eigenspace D.toLinearMap (μ : K))
              ha (fun μ u hu ↦ ?_) (by rw [zero_mul]; exact Submodule.zero_mem _)
              (fun _ _ h1 h2 ↦ by rw [add_mul]; exact Submodule.add_mem _ h1 h2)
            refine Submodule.iSup_induction
              (p := fun ν : M ↦ Module.End.eigenspace D.toLinearMap (ν : K))
              (motive := fun y ↦ u * y ∈ ⨆ μ : M, Module.End.eigenspace D.toLinearMap (μ : K))
              hb (fun ν v hv ↦ Submodule.mem_iSup_of_mem (μ + ν) ?_)
              (by rw [mul_zero]; exact Submodule.zero_mem _)
              (fun _ _ h1 h2 ↦ by rw [mul_add]; exact Submodule.add_mem _ h1 h2)
            rw [Module.End.mem_eigenspace_iff] at hu hv ⊢
            have hu' : D u = (μ : K) • u := hu
            have hv' : D v = (ν : K) • v := hv
            change D (u * v) = ((μ + ν : M) : K) • (u * v)
            rw [AddSubgroup.coe_add, D.leibniz, hu', hv', smul_eq_mul, smul_eq_mul,
              Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_add]
            ring
          one_mem' := Submodule.mem_iSup_of_mem (0 : M) (by
            rw [Module.End.mem_eigenspace_iff]
            change D 1 = ((0 : M) : K) • 1
            rw [AddSubgroup.coe_zero, D.map_one_eq_zero, zero_smul])
          add_mem' := fun ha hb ↦ Submodule.add_mem _ ha hb
          zero_mem' := Submodule.zero_mem _
          algebraMap_mem' := fun r ↦ Submodule.mem_iSup_of_mem (0 : M) (by
            rw [Module.End.mem_eigenspace_iff]
            change D (algebraMap K A r) = ((0 : M) : K) • algebraMap K A r
            rw [AddSubgroup.coe_zero, D.map_algebraMap, zero_smul]) }
      rw [eq_top_iff]
      have hle : (⊤ : Subalgebra K A) ≤ Alg := by
        rw [← hS, Algebra.adjoin_le_iff]
        intro x hx
        have hxs := hs_of x (Finset.mem_coe.mp hx)
        have hsub : (⨆ μ ∈ s_of x (Finset.mem_coe.mp hx),
            Module.End.eigenspace D.toLinearMap μ) ≤
            ⨆ μ : M, Module.End.eigenspace D.toLinearMap (μ : K) := by
          refine iSup₂_le fun μ hμ ↦ ?_
          have hμM : μ ∈ M := Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_biUnion.mpr ⟨⟨x, Finset.mem_coe.mp hx⟩, Finset.mem_attach _ _, hμ⟩))
          exact le_iSup (fun ν : M ↦ Module.End.eigenspace D.toLinearMap (ν : K)) ⟨μ, hμM⟩
        exact hsub hxs
      exact fun _ _ ↦ hle Algebra.mem_top
    have hex_ev : ∃ (μ₀ : K) (v : A), μ₀ ≠ 0 ∧ v ≠ 0 ∧
        v ∈ Module.End.eigenspace D.toLinearMap μ₀ := by
      by_contra hnone
      push Not at hnone
      apply hD0
      ext a
      rw [zero_apply]
      have ha : a ∈ ⨆ μ : K, Module.End.eigenspace D.toLinearMap μ := by
        rw [(isSemisimple_iff D).mp hDs_ss]; exact Submodule.mem_top
      refine Submodule.iSup_induction (p := fun μ : K ↦ Module.End.eigenspace D.toLinearMap μ)
        (motive := fun y ↦ D y = 0) ha (fun μ v hv ↦ ?_) (map_zero D)
        (fun _ _ h1 h2 ↦ by rw [map_add, h1, h2, add_zero])
      by_cases hμ : μ = 0
      · subst hμ; simpa [Module.End.mem_eigenspace_iff] using hv
      · have hv0 : v = 0 := by
          by_contra hvne
          exact hnone μ v hμ hvne hv
        rw [hv0, map_zero]
    rcases hex_ev with ⟨μ₀, v, hμ0, hv0, hv_eig⟩
    have hμM : μ₀ ∈ M := by
      by_contra hnot
      have hdisj : Disjoint (Module.End.eigenspace D.toLinearMap μ₀)
          (⨆ μ ∈ (M : Set K), Module.End.eigenspace D.toLinearMap μ) :=
        (Module.End.eigenspaces_iSupIndep D.toLinearMap).disjoint_biSup hnot
      have hle_M : (⨆ μ : M, Module.End.eigenspace D.toLinearMap (μ : K)) ≤
          ⨆ μ ∈ (M : Set K), Module.End.eigenspace D.toLinearMap μ :=
        iSup_le fun μ ↦ le_iSup₂ (f := fun ν (_ : ν ∈ (M : Set K)) ↦
          Module.End.eigenspace D.toLinearMap ν) (μ : K) μ.property
      have htop : (⨆ μ ∈ (M : Set K), Module.End.eigenspace D.toLinearMap μ) = ⊤ :=
        eq_top_iff.mpr (hM_span ▸ hle_M)
      rw [htop, disjoint_top] at hdisj
      rw [hdisj, Submodule.mem_bot] at hv_eig
      exact hv0 hv_eig
    have : Module.Finite ℤ Msub := Module.Finite.span_of_finite ℤ (Finset.finite_toSet Λ₀)
    obtain ⟨r, b⟩ : Σ r : ℕ, Module.Basis (Fin r) ℤ Msub := Module.basisOfFiniteTypeTorsionFree'
    have hμ_ne0 : (⟨μ₀, hμM⟩ : Msub) ≠ 0 := fun h ↦ hμ0 (congrArg Subtype.val h)
    have hex_i0 : ∃ i₀ : Fin r, b.repr ⟨μ₀, hμM⟩ i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hμ_ne0
      apply b.repr.injective
      ext i
      simp [hall i]
    obtain ⟨i₀, hi0⟩ := hex_i0
    let χ : M → Kˣ := fun μ ↦ (Units.mk0 (2 : K) (by norm_num)) ^ (b.repr ⟨μ.val, μ.property⟩ i₀)
    have hχ0 : χ 0 = 1 := by simp [χ]
    have hχadd : ∀ μ ν : M, χ (μ + ν) = χ μ * χ ν := fun μ ν ↦ by
      simp only [χ]
      have hsum : b.repr (⟨(μ + ν : M).val, (μ + ν).property⟩ : Msub) i₀ =
          b.repr (⟨μ.val, μ.property⟩ : Msub) i₀ + b.repr (⟨ν.val, ν.property⟩ : Msub) i₀ := by
        have hadd' : (⟨(μ + ν : M).val, (μ + ν).property⟩ : Msub) =
            ⟨μ.val, μ.property⟩ + ⟨ν.val, ν.property⟩ := rfl
        rw [hadd', map_add, add_apply]
      rw [hsum, zpow_add]
    let φ := D.eigenspaceScaleAlgEquiv M hM_span χ hχ0 hχadd
    refine ⟨φ, D.eigenspaceScaleAlgEquiv_mem_isotropySubgroup M hM_span χ hχ0 hχadd, ?_⟩
    intro h1
    have hφv := DFunLike.congr_fun h1 v
    rw [AlgEquiv.one_apply,
      eigenspaceScaleAlgEquiv_apply_of_mem D M hM_span χ hχ0 hχadd ⟨μ₀, hμM⟩ hv_eig] at hφv
    have hχ1 : (χ ⟨μ₀, hμM⟩ : K) = 1 := by
      have hsub : ((χ ⟨μ₀, hμM⟩ : K) - 1) • v = 0 := by
        rw [sub_smul, one_smul, hφv, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv0)
    have h2_pow : (2 : K) ^ (b.repr ⟨μ₀, hμM⟩ i₀) = 1 := by
      simpa [χ] using hχ1
    have hzero_pow : ∀ k : ℤ, (2 : K) ^ k = 1 → k = 0 := fun k hk ↦ by
      rcases k with n | n
      · rw [Int.ofNat_eq_natCast, zpow_natCast] at hk
        have hnat : ((2 ^ n : ℕ) : K) = ((1 : ℕ) : K) := by simpa using hk
        have h2n : 2 ^ n = 1 := Nat.cast_injective hnat
        have hn0 : n = 0 := by
          by_contra hn
          have : 1 < 2 ^ n := Nat.one_lt_pow hn (by omega)
          omega
        simp [hn0]
      · rw [zpow_negSucc] at hk
        have hpos : (2 : K) ^ (n + 1) = 1 := inv_eq_one.mp hk
        have hnat : ((2 ^ (n + 1) : ℕ) : K) = ((1 : ℕ) : K) := by simpa using hpos
        have h2n : 2 ^ (n + 1) = 1 := Nat.cast_injective hnat
        have : 1 < 2 ^ (n + 1) := Nat.one_lt_pow (Nat.succ_ne_zero n) (by omega)
        omega
    exact hi0 (hzero_pow _ h2_pow)
  · let : Algebra ℚ A := RingHom.toAlgebra ((algebraMap K A).comp (algebraMap ℚ K))
    have hDn_nil : Dn.IsLocallyNilpotent := D.isLocallyNilpotent_lfNilpotentPart hD
    let φ : A ≃ₐ[K] A := Dn.taylorExpAlgEquiv hDn_nil
    have hφ_mem : φ ∈ D.isotropySubgroup := by
      rw [mem_isotropySubgroup_iff_commute]
      intro a
      have hcomm_Dn : ⁅Dn, D⁆ = 0 := by
        rw [← neg_eq_zero, ← lie_skew]
        change - -⁅D, D.lfNilpotentPart hD⁆ = 0
        rw [D.lie_self_lfNilpotentPart hD, neg_zero, neg_zero]
      have hmem := Dn.mem_isotropySubgroup_taylorExpAlgEquiv hDn_nil hcomm_Dn
      exact (mem_isotropySubgroup_iff_commute D φ).mp hmem a
    refine ⟨φ, hφ_mem, ?_⟩
    intro h1
    have hex_a : ∃ a : A, Dn a ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hDn0 (Derivation.ext hall)
    obtain ⟨a, ha⟩ := hex_a
    let m := Nat.find (hDn_nil a)
    have hm_spec : (⇑Dn)^[m] a = 0 := Nat.find_spec (hDn_nil a)
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm_cases : m = 0 ∨ m = 1 := by omega
      rcases hm_cases with h0 | h1'
      · rw [h0] at hm_spec
        change a = 0 at hm_spec
        exact ha (by rw [hm_spec, map_zero])
      · rw [h1'] at hm_spec
        exact ha hm_spec
    let b : A := (⇑Dn)^[m - 2] a
    have hDb_ne : Dn b ≠ 0 := by
      have hmin := Nat.find_min (hDn_nil a) (show m - 1 < m by omega)
      rw [show b = (⇑Dn)^[m - 2] a from rfl, ← Function.iterate_succ_apply' (⇑Dn) (m - 2) a,
        show (m - 2).succ = m - 1 by omega]
      exact hmin
    have hDDb : (⇑Dn)^[2] b = 0 := by
      rw [show b = (⇑Dn)^[m - 2] a from rfl, ← Function.iterate_add_apply (⇑Dn) 2 (m - 2) a,
        show 2 + (m - 2) = m by omega]
      exact hm_spec
    have hφb : φ b = b := DFunLike.congr_fun h1 b
    rw [taylorExpAlgEquiv_apply_eq_sum hDn_nil hDDb, Finset.sum_range_succ, Finset.sum_range_one]
      at hφb
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, Function.iterate_zero,
      id_eq, Nat.factorial_one, Function.iterate_one] at hφb
    have : Dn b = 0 := (add_left_cancel (a := b) (by simpa using hφb.symm)).symm
    exact hDb_ne this

end NontrivialIsotropy

end Derivation
