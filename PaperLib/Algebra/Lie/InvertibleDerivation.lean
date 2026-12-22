module

public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import PaperLib.Algebra.Lie.DoubleExtension
public import TauCeti.Algebra.Lie.Derivation.JordanChevalley

import Mathlib.Algebra.Lie.Engel
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.Algebra.Lie.Derivation.BaseChange
import TauCeti.Algebra.Lie.NilpotentExtension

/-!
# Invertible Derivations, Jacobson's Nilpotency Theorem, and Symplectic Quadratic Lie Algebras

This module develops three connected pillars around invertible derivations of Lie algebras:

1. **Generalized eigenspaces and Jacobson's 1955 theorem**: building on
   `LieDerivation.pow_sub_smul_one_apply_lie` and `LieDerivation.lie_mem_maxGenEigenspace` from
   `TauCeti.Algebra.Lie.Derivation.JordanChevalley`, we provide the range-indexed twisted Leibniz
   rule (`LieDerivation.pow_sub_smul_one_apply_lie_range`), triviality of the zero generalized
   eigenspace for injective derivations (`LieDerivation.maxGenEigenspace_zero_eq_bot_of_injective`),
   **Jacobson's 1955 theorem** (`LieAlgebra.isNilpotent_of_bijective_lieDerivation` and
   `LieAlgebra.isNilpotent_of_injective_lieDerivation`), and the $3$-dimensional characteristic-$2$
   sharpness counterexample `LieAlgebra.CharTwoNonNilp` with bijective derivation
   `LieAlgebra.charTwoNonNilpDeriv`.
2. **Symplectic quadratic Lie algebras (`[BBM]` theorem)**: defining scalar-valued Lie $2$-cocycles
   `LinearMap.BilinForm.IsLieTwoCocycle`, we construct the canonical alternating $B$-skew Lie
   derivation `LinearMap.BilinForm.sympQuadLieDerivation` (`B (D x) y = ω x y`), prove its
   bijectivity and resulting characteristic-zero nilpotency
   (`LieAlgebra.isNilpotent_of_symplecticQuadratic`), and establish symmetry, nondegeneracy,
   left-multiplication skewness, Lie-admissibility, and Koszul's formula for the deformed metric
   `LinearMap.BilinForm.deformedMetric` and any Chu product.
3. **Cotangent symplectic quadratic lifts and witnesses**: for any $R$-Lie algebra $T$ and
   derivation $\delta \in \mathrm{Der}_R(T)$, we lift $\delta$ to an alternating
   `Cotangent.bilinForm`-skew derivation `LieAlgebra.Cotangent.liftDeriv` on $T^* T$, define the
   associated alternating $2$-cocycle `LieAlgebra.Cotangent.liftOmega`, prove bijectivity and
   nondegeneracy under projectivity of $T$ and bijectivity of $\delta$, and provide nontrivial
   positive and negative witnesses.

## Main declarations

* `LieDerivation.pow_sub_smul_one_apply_lie_range`,
  `LieDerivation.maxGenEigenspace_zero_eq_bot_of_injective`,
  `LieAlgebra.isNilpotent_of_bijective_lieDerivation`,
  `LieAlgebra.isNilpotent_of_injective_lieDerivation`, `LieAlgebra.CharTwoNonNilp`,
  `LieAlgebra.charTwoNonNilpDeriv`, `LieAlgebra.bijective_charTwoNonNilpDeriv`,
  `LieAlgebra.not_isNilpotent_charTwoNonNilp`.
* `LinearMap.BilinForm.IsLieTwoCocycle`, `LinearMap.BilinForm.isLieTwoCocycle_bilinDeriv`,
  `LinearMap.BilinForm.sympQuadDeriv`, `LinearMap.BilinForm.sympQuadLieDerivation`,
  `LinearMap.BilinForm.isAltBilinSkew_sympQuadLieDerivation`,
  `LinearMap.BilinForm.bijective_sympQuadLieDerivation`,
  `LieAlgebra.isNilpotent_of_symplecticQuadratic`, `LinearMap.BilinForm.deformedMetric`,
  `LinearMap.BilinForm.deformedMetric_leftMul_skew`, `LinearMap.BilinForm.sub_eq_lie_of_chu`,
  `LinearMap.BilinForm.two_nsmul_apply_leftMul_eq_koszul`,
  `LinearMap.BilinForm.two_nsmul_deformedMetric_sympQuad_eq_koszul`.
* `LieAlgebra.Cotangent.liftDeriv`, `LieAlgebra.Cotangent.isAltBilinSkew_liftDeriv`,
  `LieAlgebra.Cotangent.bijective_liftDeriv`, `LieAlgebra.Cotangent.liftOmega`,
  `LieAlgebra.Cotangent.isAlt_liftOmega`, `LieAlgebra.Cotangent.isLieTwoCocycle_liftOmega`,
  `LieAlgebra.Cotangent.nondegenerate_liftOmega`, `LieAlgebra.Cotangent.abelianLiftWitness`,
  `LieAlgebra.Cotangent.not_nondegenerate_liftOmega_zero`.
-/

public section

/-! ### Part 1: Generalized Eigenspaces and Jacobson's 1955 Theorem -/

namespace LieDerivation

section GeneralizedEigenspace

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Range-indexed form of the twisted Leibniz rule for a Lie derivation `D`. -/
theorem pow_sub_smul_one_apply_lie_range (D : LieDerivation R L L) (μ ν : R) (n : ℕ) (a b : L) :
    (((D : Module.End R L) - (μ + ν) • 1) ^ n) ⁅a, b⁆ =
      ∑ i ∈ Finset.range (n + 1), n.choose i •
        ⁅(((D : Module.End R L) - μ • 1) ^ i) a,
          (((D : Module.End R L) - ν • 1) ^ (n - i)) b⁆ := by
  rw [D.pow_sub_smul_one_apply_lie μ ν n a b]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ n.choose i •
      ⁅(((D : Module.End R L) - μ • 1) ^ i) a, (((D : Module.End R L) - ν • 1) ^ j) b⁆) n

/-- An injective Lie derivation has trivial zero generalized eigenspace. -/
theorem maxGenEigenspace_zero_eq_bot_of_injective (D : LieDerivation R L L)
    (hD : Function.Injective D) :
    Module.End.maxGenEigenspace (D : Module.End R L) 0 = ⊥ := by
  rw [eq_bot_iff]; intro x hx
  rw [Module.End.mem_maxGenEigenspace] at hx
  obtain ⟨k, hk⟩ := hx; rw [Submodule.mem_bot]
  have hzero : (((D : Module.End R L) ^ k) x) = 0 := by simpa using hk
  clear hk
  induction k with
  | zero => simpa using hzero
  | succ k ih => exact ih (hD (by simpa [pow_succ', mul_apply_eq_comp] using hzero))

end GeneralizedEigenspace
end LieDerivation

namespace LieAlgebra

section Jacobson

private lemma ad_pow_mem_maxGenEigenspace {F M : Type*} [Field F] [LieRing M] [LieAlgebra F M]
    (D : LieDerivation F M M) {α β : F} {x y : M}
    (hx : x ∈ Module.End.maxGenEigenspace (D : Module.End F M) α)
    (hy : y ∈ Module.End.maxGenEigenspace (D : Module.End F M) β) (k : ℕ) :
    ((LieAlgebra.ad F M x) ^ k) y ∈
      Module.End.maxGenEigenspace (D : Module.End F M) (β + k • α) := by
  induction k with
  | zero => simpa using hy
  | succ k ih =>
    have hstep := D.lie_mem_maxGenEigenspace hx ih
    have hpow : ((LieAlgebra.ad F M x) ^ (k + 1)) y = ⁅x, ((LieAlgebra.ad F M x) ^ k) y⁆ := by
      simp [pow_succ']
    have hscalar : α + (β + k • α) = β + (k + 1) • α := by rw [succ_nsmul]; abel
    rwa [hpow, ← hscalar]

private lemma isNilpotent_ad_of_mem_maxGenEigenspace {F M : Type*} [Field F] [CharZero F]
    [LieRing M] [LieAlgebra F M] [FiniteDimensional F M] (D : LieDerivation F M M)
    (hD : Function.Injective D)
    (hspan : ⨆ μ, Module.End.maxGenEigenspace (D : Module.End F M) μ = ⊤)
    {α : F} {x : M} (hx : x ∈ Module.End.maxGenEigenspace (D : Module.End F M) α) :
    IsNilpotent (LieAlgebra.ad F M x) := by
  by_cases hα : α = 0
  · subst hα; rw [D.maxGenEigenspace_zero_eq_bot_of_injective hD, Submodule.mem_bot] at hx
    subst hx; exact ⟨1, by simp⟩
  · refine ((LinearMap.charpoly_nilpotent_tfae (LieAlgebra.ad F M x)).out 1 3).mpr ?_
    suffices hle : (⊤ : Submodule F M) ≤
        Module.End.maxGenEigenspace (LieAlgebra.ad F M x) 0 by
      intro y
      have hy : y ∈ Module.End.maxGenEigenspace (LieAlgebra.ad F M x) 0 := hle trivial
      rw [Module.End.mem_maxGenEigenspace] at hy; simpa using hy
    rw [← hspan, iSup_le_iff]; intro β y hy
    rw [Module.End.mem_maxGenEigenspace]; by_contra hne; push Not at hne
    have hnz : ∀ k : ℕ, ((LieAlgebra.ad F M x) ^ k) y ≠ 0 :=
      fun k hk ↦ hne k (by simpa using hk)
    set n := Module.finrank F M + 1
    let idx : Fin n → F := fun k ↦ β + (k : ℕ) • α
    have hidx : Function.Injective idx := fun i j hij ↦ by
      have hsub : ((i : ℕ) : F) * α = ((j : ℕ) : F) * α := by
        simpa [idx, nsmul_eq_mul] using add_left_cancel hij
      exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ hα hsub))
    have hind : LinearIndependent F (fun k : Fin n ↦ ((LieAlgebra.ad F M x) ^ (k : ℕ)) y) :=
      ((Module.End.independent_maxGenEigenspace (D : Module.End F M)).comp hidx).linearIndependent
        _ (fun k ↦ ad_pow_mem_maxGenEigenspace D hx hy k) (fun k ↦ hnz k)
    have hcard : Fintype.card (Fin n) ≤ Module.finrank F M := hind.fintype_card_le_finrank
    simp [n] at hcard

private lemma exists_mem_maxGenEigenspace_sub_mem {F M : Type*} [Field F] [IsAlgClosed F]
    [AddCommGroup M] [Module F M] [FiniteDimensional F M] (f : Module.End F M)
    {p : Submodule F M} (hp : ∀ x ∈ p, f x ∈ p) {α : F} {m : M}
    (hm : (f - α • 1) m ∈ p) :
    ∃ mα ∈ Module.End.maxGenEigenspace f α, m - mα ∈ p := by
  classical
  have hspan : ⨆ μ, Module.End.maxGenEigenspace f μ = ⊤ :=
    Module.End.iSup_maxGenEigenspace_eq_top f
  obtain ⟨c, hc_mem, hc_sum⟩ :=
    (Submodule.mem_iSup_iff_exists_finsupp _ _).mp (hspan ▸ Submodule.mem_top (x := m))
  let g : Module.End F M := f - α • 1
  have hg_comm : Commute f g := Algebra.mul_sub_algebraMap_commutes f α
  have hg_p : Set.MapsTo g p p := fun x hx ↦ p.sub_mem (hp x hx) (p.smul_mem α hx)
  have hgm_mem : g m ∈ ⨆ μ, p ⊓ Module.End.maxGenEigenspace f μ := by
    have hp_eq := Submodule.eq_iSup_inf_genEigenspace (p := p) (f := f) ⊤ hp hspan
    simpa only [← hp_eq] using hm
  obtain ⟨d, hd_mem, hd_sum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hgm_mem
  have hgm_eq : ∑ μ ∈ c.support ∪ d.support, g (c μ) = ∑ μ ∈ c.support ∪ d.support, d μ := by
    have h1 : ∑ μ ∈ c.support ∪ d.support, g (c μ) = g m := by
      rw [← map_sum, ← hc_sum, Finsupp.sum]
      congr 1
      exact (Finset.sum_subset Finset.subset_union_left fun μ _ hμ ↦
        Finsupp.notMem_support_iff.mp hμ).symm
    have h2 : ∑ μ ∈ c.support ∪ d.support, d μ = g m := by
      rw [← hd_sum, Finsupp.sum]
      exact (Finset.sum_subset Finset.subset_union_right fun μ _ hμ ↦
        Finsupp.notMem_support_iff.mp hμ).symm
    exact h1.trans h2.symm
  have hgd : ∀ μ ∈ c.support ∪ d.support, g (c μ) = d μ :=
    (iSupIndep_iff_finsetSum_eq_imp_eq _).mp
      (Module.End.independent_maxGenEigenspace f)
      (c.support ∪ d.support) (fun μ ↦ g (c μ)) (fun μ ↦ d μ)
      (fun μ _ ↦ ⟨f.mapsTo_maxGenEigenspace_of_comm hg_comm μ (hc_mem μ), (hd_mem μ).2⟩)
      hgm_eq
  have hcomp_p : ∀ μ ∈ c.support, μ ≠ α → c μ ∈ p := by
    intro μ hμs hμα
    have hgc_p : g (c μ) ∈ p := by
      rw [hgd μ (Finset.mem_union_left _ hμs)]; exact (hd_mem μ).1
    have h_inj : Set.InjOn g (Module.End.maxGenEigenspace f μ : Set M) := by
      apply LinearMap.injOn_of_disjoint_ker subset_rfl
      have hker : LinearMap.ker g = Module.End.eigenspace f α := by
        ext x; simp [g, sub_eq_zero]
      rw [hker]
      exact (f.disjoint_genEigenspace hμα ⊤ 1).mono_right le_rfl
    have h_maps : Set.MapsTo g (p ⊓ Module.End.maxGenEigenspace f μ : Submodule F M)
        (p ⊓ Module.End.maxGenEigenspace f μ : Submodule F M) :=
      hg_p.inter_inter (f.mapsTo_maxGenEigenspace_of_comm hg_comm μ)
    have h_surj : Set.SurjOn g (p ⊓ Module.End.maxGenEigenspace f μ : Submodule F M)
        (p ⊓ Module.End.maxGenEigenspace f μ : Submodule F M) :=
      (LinearMap.injOn_iff_surjOn h_maps).mp (h_inj.mono Set.inter_subset_right)
    obtain ⟨y, ⟨hy_p, hy_gen⟩, hy_eq⟩ :=
      h_surj ⟨hgc_p, f.mapsTo_maxGenEigenspace_of_comm hg_comm μ (hc_mem μ)⟩
    exact (h_inj hy_gen (hc_mem μ) hy_eq) ▸ hy_p
  refine ⟨c α, hc_mem α, ?_⟩
  rw [← hc_sum, Finsupp.sum]
  by_cases hαs : α ∈ c.support
  · rw [← Finset.add_sum_erase _ _ hαs, add_sub_cancel_left]
    exact p.sum_mem fun μ hμ ↦
      hcomp_p μ (Finset.mem_of_mem_erase hμ) (Finset.ne_of_mem_erase hμ)
  · rw [Finsupp.notMem_support_iff.mp hαs, sub_zero]
    exact p.sum_mem fun μ hμ ↦ hcomp_p μ hμ (fun h ↦ hαs (h ▸ hμ))

private lemma isNilpotent_of_bijective_lieDerivation_algClosed {F M : Type*} [Field F]
    [IsAlgClosed F] [CharZero F] [LieRing M] [LieAlgebra F M] [FiniteDimensional F M]
    (D : LieDerivation F M M) (hD : Function.Bijective D) : LieRing.IsNilpotent M := by
  let s : Set (LieSubalgebra F M) :=
    {H | (∀ h ∈ H, D h ∈ H) ∧ LieModule.IsNilpotent H M}
  have hbot_inv : ∀ h ∈ (⊥ : LieSubalgebra F M), D h ∈ (⊥ : LieSubalgebra F M) := by
    intro h hh; rw [LieSubalgebra.mem_bot] at hh ⊢; simp [hh]
  have hbot_nilp : LieModule.IsNilpotent (⊥ : LieSubalgebra F M) M := by
    rw [LieModule.isNilpotent_iff F]; refine ⟨1, ?_⟩
    rw [eq_bot_iff, LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
      LieSubmodule.lie_le_iff]
    intro x _ m _
    have hx0 : (x : M) = 0 := (LieSubalgebra.mem_bot x.val).mp x.property
    rw [LieSubmodule.mem_bot, LieSubalgebra.coe_bracket_of_module, hx0, zero_lie]
  obtain ⟨H, ⟨hH_inv, hH_nilp⟩, hH_max⟩ :=
    (LieSubalgebra.wellFoundedGT_of_noetherian F M).has_min s ⟨⊥, hbot_inv, hbot_nilp⟩
  by_cases hH_top : H = ⊤
  · exact (LieModule.isNilpotent_of_top_iff (R := F) (L := M) (M := M)).mp (hH_top ▸ hH_nilp)
  · exfalso
    let Q := M ⧸ H.toLieSubmodule
    let π : M →ₗ⁅F, H⁆ Q := LieSubmodule.Quotient.mk' H.toLieSubmodule
    have hQ_nontriv : Nontrivial Q :=
      Submodule.Quotient.nontrivial_iff.mpr fun htop ↦
        hH_top ((LieSubalgebra.toSubmodule_inj H ⊤).mp htop)
    have hQ_nilp : LieModule.IsNilpotent H Q :=
      Function.Surjective.lieModuleIsNilpotent (f := LieHom.id) (g := π.toLinearMap)
        (hf_surj := Function.surjective_id) (hfg := fun h m ↦ (π.map_lie h m).symm)
        (hg_surj := LieSubmodule.Quotient.surjective_mk' H.toLieSubmodule)
    let Z : LieSubmodule F H Q := LieModule.maxTrivSubmodule F H Q
    have hZ_nontriv : Nontrivial Z := LieModule.nontrivial_max_triv_of_isNilpotent F H Q
    have hH_maps : H.toSubmodule ≤ H.toSubmodule.comap D.toLinearMap := fun h hh ↦ hH_inv h hh
    let DQ : Module.End F Q := H.toSubmodule.mapQ H.toSubmodule D.toLinearMap hH_maps
    have hDQ_mk : ∀ m : M, DQ (π m) = π (D m) := fun _ ↦ rfl
    have hDQ_Z : ∀ z ∈ (Z : Submodule F Q), DQ z ∈ (Z : Submodule F Q) := by
      intro z hz
      obtain ⟨m, rfl⟩ := LieSubmodule.Quotient.surjective_mk' H.toLieSubmodule z
      rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule] at hz ⊢
      intro h
      have hhm : ⁅(h : M), m⁆ ∈ H := by
        have hz0 := hz h
        rw [← π.map_lie h m, LieSubmodule.Quotient.mk_eq_zero] at hz0
        exact hz0
      have hDhm : ⁅D (h : M), m⁆ ∈ H := by
        have hz0 := hz ⟨D (h : M), hH_inv h.val h.property⟩
        rw [← π.map_lie ⟨D (h : M), hH_inv h.val h.property⟩ m, LieSubmodule.Quotient.mk_eq_zero]
            at hz0
        exact hz0
      rw [hDQ_mk, ← π.map_lie h (D m), LieSubmodule.Quotient.mk_eq_zero]
      change ⁅(h : M), D m⁆ ∈ H
      rw [eq_sub_of_add_eq (D.apply_lie_eq_add (h : M) m).symm]
      exact H.sub_mem (hH_inv _ hhm) hDhm
    let DZ : Module.End F Z := DQ.restrict hDQ_Z
    obtain ⟨α, hα⟩ := Module.End.exists_eigenvalue DZ
    obtain ⟨z, hz_mem, hz_ne⟩ := hα.exists_hasEigenvector
    have hz_eig : DQ z.val = α • z.val :=
      congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hz_mem)
    obtain ⟨m, hm_eq⟩ := LieSubmodule.Quotient.surjective_mk' H.toLieSubmodule z.val
    have hDm_sub : ((D : Module.End F M) - α • 1) m ∈ H.toSubmodule := by
      change D m - α • m ∈ H.toLieSubmodule
      rw [← LieSubmodule.Quotient.mk_eq_zero, map_sub, map_smul, ← hDQ_mk, hm_eq, hz_eig, sub_self]
    obtain ⟨mα, hmα_gen, hm_sub⟩ :=
      exists_mem_maxGenEigenspace_sub_mem (D : Module.End F M) hH_inv hDm_sub
    have hmα_mk : π mα = z.val := by
      have hsub0 : π (m - mα) = 0 := (LieSubmodule.Quotient.mk_eq_zero (N := H.toLieSubmodule)).mpr
        hm_sub
      rw [map_sub, sub_eq_zero] at hsub0
      exact hsub0.symm.trans hm_eq
    have hmα_notMem : mα ∉ H := fun hmem ↦ hz_ne (Subtype.ext (by
      rw [← hmα_mk]; exact (LieSubmodule.Quotient.mk_eq_zero (N := H.toLieSubmodule)).mpr hmem))
    have hmα_norm : mα ∈ H.normalizer := by
      rw [LieSubalgebra.mem_normalizer_iff']; intro h hh
      have hz0 := (LieModule.mem_maxTrivSubmodule _ _ _ _).mp z.property ⟨h, hh⟩
      rw [← hmα_mk, ← π.map_lie ⟨h, hh⟩ mα, LieSubmodule.Quotient.mk_eq_zero] at hz0
      exact hz0
    have hDmα_sub : D mα - α • mα ∈ H := by
      change D mα - α • mα ∈ H.toLieSubmodule
      rw [← LieSubmodule.Quotient.mk_eq_zero, map_sub, map_smul, ← hDQ_mk, hmα_mk, hz_eig, sub_self]
    have hmα_nilp : IsNilpotent (LieModule.toEnd F M M mα) :=
      isNilpotent_ad_of_mem_maxGenEigenspace D hD.1
        (Module.End.iSup_maxGenEigenspace_eq_top (D : Module.End F M)) hmα_gen
    let H' : LieSubalgebra F M := LieSubalgebra.lieSpan F M (insert mα (H : Set M))
    have hH'_gt : H < H' := LieSubalgebra.lt_lieSpan_insert H hmα_notMem
    have hH'_nilp : LieModule.IsNilpotent H' M :=
      H.lieModule_isNilpotent_lieSpan_insert hmα_norm hmα_nilp
    have hH'_inv : ∀ x ∈ H', D x ∈ H' := by
      intro x hx
      obtain ⟨t, h, hh, rfl⟩ := (LieSubalgebra.mem_lieSpan_insert_iff H hmα_norm).mp hx
      have hdecomp : D (t • mα + h) = (t * α) • mα + (t • (D mα - α • mα) + D h) := by
        rw [map_add, map_smul, smul_sub, smul_smul]; abel
      rw [hdecomp]
      exact H.smul_add_mem_lieSpan_insert (t * α)
        (H.add_mem (H.smul_mem t hDmα_sub) (hH_inv h hh))
    exact hH_max H' ⟨hH'_inv, hH'_nilp⟩ hH'_gt

/-- **Jacobson's 1955 theorem**: every finite-dimensional Lie algebra over a field of
characteristic zero admitting a bijective Lie derivation is nilpotent. -/
theorem isNilpotent_of_bijective_lieDerivation {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (D : LieDerivation K L L) (hD : Function.Bijective D) : LieRing.IsNilpotent L := by
  let Kbar := AlgebraicClosure K
  let Dbar : LieDerivation Kbar (TensorProduct K Kbar L) (TensorProduct K Kbar L) :=
    D.baseChange Kbar
  have hDbar : Function.Bijective Dbar := by
    let e : L ≃ₗ[K] L := LinearEquiv.ofBijective D.toLinearMap hD
    have he : (e.baseChange K Kbar L L : TensorProduct K Kbar L → TensorProduct K Kbar L) = Dbar :=
      by
        ext z
        induction z using TensorProduct.inductionOn with
        | tmul a x => simp [e, Dbar]
        | add x y hx hy => simp [hx, hy]
    rw [← he]
    exact (e.baseChange K Kbar L L).bijective
  have hnilp_bar : LieRing.IsNilpotent (TensorProduct K Kbar L) :=
    isNilpotent_of_bijective_lieDerivation_algClosed Dbar hDbar
  let ι : L →ₗ⁅K⁆ TensorProduct K Kbar L :=
    { toLinearMap := TensorProduct.mk K Kbar L 1
      map_lie' := fun {x y} ↦ by simp [LieAlgebra.ExtendScalars.bracket_tmul] }
  have hι_inj : Function.Injective ι := fun x y hxy ↦ by
    have h0 : (1 : Kbar) ⊗ₜ[K] (x - y) = 0 := by rw [TensorProduct.tmul_sub, sub_eq_zero]; exact hxy
    exact sub_eq_zero.mp ((Module.FaithfullyFlat.one_tmul_eq_zero_iff (R := K) (A := Kbar)
      (m := x - y)).mp h0)
  exact hι_inj.lieAlgebra_isNilpotent

/-- **Jacobson's 1955 theorem (injective form)**: every finite-dimensional Lie algebra over a field
of characteristic zero admitting an injective Lie derivation is nilpotent. -/
theorem isNilpotent_of_injective_lieDerivation {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (D : LieDerivation K L L) (hD : Function.Injective D) : LieRing.IsNilpotent L :=
  isNilpotent_of_bijective_lieDerivation D ⟨hD, LinearMap.injective_iff_surjective.mp hD⟩

end Jacobson

/-! ### Part 2: Characteristic-$2$ Sharpness Counterexample -/

section CharTwoCounterexample

/-- Explicit $3$-dimensional non-nilpotent Lie algebra over $\mathbb{F}_2 = \mathrm{ZMod}\,2$
admitting a bijective derivation of order $3$, demonstrating sharpness of the characteristic-zero
hypothesis in Jacobson's theorem.

On coordinates `(u₀, u₁, u₂)` its bracket is
`[u, v] = (u₂ (v₀ + v₁) + v₂ (u₀ + u₁), u₂ v₁ + v₂ u₁, 0)`, i.e.
`[e₂, e₀] = e₀`, `[e₂, e₁] = e₀ + e₁`, and `[e₀, e₁] = 0`. -/
@[ext]
structure CharTwoNonNilp where
  /-- Coordinate tuple in `Fin 3 → ZMod 2`. -/
  coords : Fin 3 → ZMod 2

namespace CharTwoNonNilp

instance : Zero CharTwoNonNilp := ⟨⟨0⟩⟩

instance : Add CharTwoNonNilp := ⟨fun u v ↦ ⟨u.coords + v.coords⟩⟩

instance : Neg CharTwoNonNilp := ⟨fun u ↦ ⟨-u.coords⟩⟩

instance : Sub CharTwoNonNilp := ⟨fun u v ↦ ⟨u.coords - v.coords⟩⟩

instance : SMul ℕ CharTwoNonNilp := ⟨fun n u ↦ ⟨n • u.coords⟩⟩

instance : SMul ℤ CharTwoNonNilp := ⟨fun n u ↦ ⟨n • u.coords⟩⟩

instance : SMul (ZMod 2) CharTwoNonNilp := ⟨fun r u ↦ ⟨r • u.coords⟩⟩

@[simp, grind =] theorem zero_coords : (0 : CharTwoNonNilp).coords = 0 := rfl

@[simp, grind =] theorem add_coords (u v : CharTwoNonNilp) :
    (u + v).coords = u.coords + v.coords := rfl

@[simp, grind =] theorem neg_coords (u : CharTwoNonNilp) : (-u).coords = -u.coords := rfl

@[simp, grind =] theorem sub_coords (u v : CharTwoNonNilp) :
    (u - v).coords = u.coords - v.coords := rfl

@[simp, grind =] theorem smul_coords (r : ZMod 2) (u : CharTwoNonNilp) :
    (r • u).coords = r • u.coords := rfl

instance : AddCommGroup CharTwoNonNilp :=
  Function.Injective.addCommGroup CharTwoNonNilp.coords (fun _ _ h ↦ CharTwoNonNilp.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module (ZMod 2) CharTwoNonNilp :=
  Function.Injective.module (ZMod 2)
    { toFun := CharTwoNonNilp.coords, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ CharTwoNonNilp.ext h) (fun _ _ ↦ rfl)

/-- Linear equivalence identifying `CharTwoNonNilp` with `Fin 3 → ZMod 2`. -/
def toCoordsLinearEquiv : CharTwoNonNilp ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun u := u.coords; invFun f := ⟨f⟩; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

instance : Module.Finite (ZMod 2) CharTwoNonNilp := Module.Finite.equiv toCoordsLinearEquiv.symm

instance : Nontrivial CharTwoNonNilp := toCoordsLinearEquiv.symm.injective.nontrivial

/-- Explicit Lie bracket on `CharTwoNonNilp`. -/
instance : Bracket CharTwoNonNilp CharTwoNonNilp where
  bracket u v :=
    ⟨![u.coords 2 * (v.coords 0 + v.coords 1) + v.coords 2 * (u.coords 0 + u.coords 1),
       u.coords 2 * v.coords 1 + v.coords 2 * u.coords 1, 0]⟩

@[simp, grind =] theorem lie_coords_zero (u v : CharTwoNonNilp) :
    ⁅u, v⁆.coords 0 =
      u.coords 2 * (v.coords 0 + v.coords 1) + v.coords 2 * (u.coords 0 + u.coords 1) := rfl

@[simp, grind =] theorem lie_coords_one (u v : CharTwoNonNilp) :
    ⁅u, v⁆.coords 1 = u.coords 2 * v.coords 1 + v.coords 2 * u.coords 1 := rfl

@[simp, grind =] theorem lie_coords_two (u v : CharTwoNonNilp) : ⁅u, v⁆.coords 2 = 0 := rfl

/-- Coordinatewise extensionality for `CharTwoNonNilp`. -/
theorem ext_coords {u v : CharTwoNonNilp} (h0 : u.coords 0 = v.coords 0)
    (h1 : u.coords 1 = v.coords 1) (h2 : u.coords 2 = v.coords 2) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> decide

instance : LieRing CharTwoNonNilp where
  add_lie u v w := ext_coords
    (by simp only [lie_coords_zero, add_coords, Pi.add_apply]; ring)
    (by simp only [lie_coords_one, add_coords, Pi.add_apply]; ring) (by simp)
  lie_add u v w := ext_coords
    (by simp only [lie_coords_zero, add_coords, Pi.add_apply]; ring)
    (by simp only [lie_coords_one, add_coords, Pi.add_apply]; ring) (by simp)
  lie_self u := ext_coords
    (by simp only [lie_coords_zero, zero_coords, Pi.zero_apply]; exact zmod2_add_self _)
    (by simp only [lie_coords_one, zero_coords, Pi.zero_apply]; exact zmod2_add_self _) (by simp)
  leibniz_lie u v w := by
    refine ext_coords ?_ ?_ (by simp)
    · simp only [lie_coords_zero, lie_coords_one, lie_coords_two, add_coords, Pi.add_apply]
      generalize u.coords 0 = u0, u.coords 1 = u1, u.coords 2 = u2,
        v.coords 0 = v0, v.coords 1 = v1, v.coords 2 = v2,
        w.coords 0 = w0, w.coords 1 = w1, w.coords 2 = w2
      fin_cases u0 <;> fin_cases u1 <;> fin_cases u2 <;>
        fin_cases v0 <;> fin_cases v1 <;> fin_cases v2 <;>
        fin_cases w0 <;> fin_cases w1 <;> fin_cases w2 <;> decide
    · simp only [lie_coords_one, lie_coords_two, add_coords, Pi.add_apply]
      generalize u.coords 1 = u1, u.coords 2 = u2, v.coords 1 = v1, v.coords 2 = v2,
        w.coords 1 = w1, w.coords 2 = w2
      fin_cases u1 <;> fin_cases u2 <;> fin_cases v1 <;> fin_cases v2 <;>
        fin_cases w1 <;> fin_cases w2 <;> decide

instance : LieAlgebra (ZMod 2) CharTwoNonNilp where
  lie_smul r u v := ext_coords
    (by simp only [lie_coords_zero, smul_coords, Pi.smul_apply, smul_eq_mul]; ring)
    (by simp only [lie_coords_one, smul_coords, Pi.smul_apply, smul_eq_mul]; ring) (by simp)

/-- First basis vector `e₀ = (1, 0, 0)` in `CharTwoNonNilp`. -/
def e₀ : CharTwoNonNilp := ⟨![1, 0, 0]⟩

/-- Third basis vector `e₂ = (0, 0, 1)` in `CharTwoNonNilp`. -/
def e₂ : CharTwoNonNilp := ⟨![0, 0, 1]⟩

@[simp] theorem lie_e₂_e₀ : ⁅e₂, e₀⁆ = e₀ := ext_coords (by decide) (by decide) (by decide)

theorem e₀_ne_zero : e₀ ≠ 0 := fun h ↦
  one_ne_zero (congrArg (fun u : CharTwoNonNilp ↦ u.coords 0) h)

end CharTwoNonNilp

/-- Explicit invertible Lie derivation on `CharTwoNonNilp` sending
`(u₀, u₁, u₂) ↦ (u₁, u₀ + u₁, u₂)`. -/
def charTwoNonNilpDeriv : LieDerivation (ZMod 2) CharTwoNonNilp CharTwoNonNilp where
  toFun u := ⟨![u.coords 1, u.coords 0 + u.coords 1, u.coords 2]⟩
  map_add' u v := CharTwoNonNilp.ext_coords rfl
    (by change (u.coords 0 + v.coords 0) + (u.coords 1 + v.coords 1) =
          (u.coords 0 + u.coords 1) + (v.coords 0 + v.coords 1); ring) rfl
  map_smul' r u := CharTwoNonNilp.ext_coords rfl
    (by change r * u.coords 0 + r * u.coords 1 = r * (u.coords 0 + u.coords 1); ring) rfl
  leibniz' u v := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    set u0 := u.coords 0; set u1 := u.coords 1; set u2 := u.coords 2
    set v0 := v.coords 0; set v1 := v.coords 1; set v2 := v.coords 2
    refine CharTwoNonNilp.ext_coords ?_ ?_ rfl
    · change u2 * v1 + v2 * u1 =
        (u2 * (v1 + (v0 + v1)) + v2 * (u0 + u1)) - (v2 * (u1 + (u0 + u1)) + u2 * (v0 + v1))
      calc u2 * v1 + v2 * u1
          = ((u2 * (v1 + (v0 + v1)) + v2 * (u0 + u1)) -
              (v2 * (u1 + (u0 + u1)) + u2 * (v0 + v1))) + (2 : ZMod 2) * (v2 * u1) := by ring
        _ = _ := by rw [h2]; ring
    · change (u2 * (v0 + v1) + v2 * (u0 + u1)) + (u2 * v1 + v2 * u1) =
        (u2 * (v0 + v1) + v2 * u1) - (v2 * (u0 + u1) + u2 * v1)
      calc (u2 * (v0 + v1) + v2 * (u0 + u1)) + (u2 * v1 + v2 * u1)
          = ((u2 * (v0 + v1) + v2 * u1) - (v2 * (u0 + u1) + u2 * v1)) +
              (2 : ZMod 2) * (u2 * v1 + v2 * u0 + v2 * u1) := by ring
        _ = _ := by rw [h2]; ring

/-- `charTwoNonNilpDeriv` is bijective, with explicit inverse
`(u₀, u₁, u₂) ↦ (u₀ + u₁, u₀, u₂)`. -/
theorem bijective_charTwoNonNilpDeriv : Function.Bijective charTwoNonNilpDeriv := by
  let inv : CharTwoNonNilp → CharTwoNonNilp :=
    fun u ↦ ⟨![u.coords 0 + u.coords 1, u.coords 0, u.coords 2]⟩
  have h2 : (2 : ZMod 2) = 0 := rfl
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun u ↦ ?_, fun u ↦ ?_⟩
  · refine CharTwoNonNilp.ext_coords ?_ (by rfl) (by rfl)
    change u.coords 1 + (u.coords 0 + u.coords 1) = u.coords 0
    calc u.coords 1 + (u.coords 0 + u.coords 1)
        = u.coords 0 + (2 : ZMod 2) * u.coords 1 := by ring
      _ = u.coords 0 := by rw [h2]; ring
  · refine CharTwoNonNilp.ext_coords (by rfl) ?_ (by rfl)
    change (u.coords 0 + u.coords 1) + u.coords 0 = u.coords 1
    calc (u.coords 0 + u.coords 1) + u.coords 0
        = u.coords 1 + (2 : ZMod 2) * u.coords 0 := by ring
      _ = u.coords 1 := by rw [h2]; ring

/-- `CharTwoNonNilp` is not nilpotent: `(ad e₂)^n e₀ = e₀ ≠ 0` for all `n : ℕ`. -/
theorem not_isNilpotent_charTwoNonNilp : ¬ LieRing.IsNilpotent CharTwoNonNilp := by
  intro hnilp
  obtain ⟨n, hn⟩ := LieModule.isNilpotent_toEnd_of_isNilpotent (ZMod 2) CharTwoNonNilp
    CharTwoNonNilp CharTwoNonNilp.e₂
  have hpow : ∀ k : ℕ,
      ((LieModule.toEnd (ZMod 2) CharTwoNonNilp CharTwoNonNilp CharTwoNonNilp.e₂) ^ k)
        CharTwoNonNilp.e₀ = CharTwoNonNilp.e₀ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => simp [pow_succ', ih]
  exact CharTwoNonNilp.e₀_ne_zero (by rw [← hpow n, hn]; rfl)

end CharTwoCounterexample
end LieAlgebra

/-! ### Part 3: Symplectic Quadratic Lie Algebras and Koszul's Formula -/

namespace LinearMap.BilinForm

section LieTwoCocycle

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A bilinear form `ω` on a Lie algebra `L` is a scalar-valued *Lie $2$-cocycle* if
`ω [x, y] z + ω [y, z] x + ω [z, x] y = 0` for all `x, y, z ∈ L`. -/
def IsLieTwoCocycle (ω : LinearMap.BilinForm R L) : Prop :=
  ∀ x y z : L, ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y = 0

/-- Definitional unfolding of `LinearMap.BilinForm.IsLieTwoCocycle`. -/
theorem isLieTwoCocycle_def (ω : LinearMap.BilinForm R L) :
    ω.IsLieTwoCocycle = ∀ x y z : L, ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y = 0 := by rfl

@[simp, grind =]
theorem isLieTwoCocycle_iff {ω : LinearMap.BilinForm R L} :
    ω.IsLieTwoCocycle ↔ ∀ x y z : L, ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y = 0 := Iff.rfl

/-- For a symmetric Lie-invariant bilinear form `B` and a `B`-skew Lie derivation `D`, the
bilinear form `(x, y) ↦ B (D x) y` satisfies the Lie $2$-cocycle identity. -/
theorem isLieTwoCocycle_bilinDeriv (B : LinearMap.BilinForm R L) (hBs : B.IsSymm)
    (hBinv : B.lieInvariant L) (D : LieDerivation R L L) (hD : D.IsBilinSkew B) :
    IsLieTwoCocycle (B.compl₁₂ D.toLinearMap LinearMap.id) := by
  intro x y z
  simp only [compl₁₂_apply, LinearMap.id_apply, LieDerivation.coeFn_coe]
  have h1 : B (D ⁅x, y⁆) z = B ⁅D x, y⁆ z + B ⁅x, D y⁆ z := by
    rw [D.apply_lie_eq_add, map_add, LinearMap.add_apply, add_comm]
  have h2 : B (D ⁅y, z⁆) x = -B ⁅y, z⁆ (D x) :=
    eq_neg_of_add_eq_zero_left (LieDerivation.isBilinSkew_iff.mp hD ⁅y, z⁆ x)
  have h3 : B (D ⁅z, x⁆) y = -B ⁅z, x⁆ (D y) :=
    eq_neg_of_add_eq_zero_left (LieDerivation.isBilinSkew_iff.mp hD ⁅z, x⁆ y)
  have hc1 : B ⁅y, z⁆ (D x) = B ⁅D x, y⁆ z := hBinv.apply_lie_cyclic hBs (D x) y z
  have hc2 : B ⁅z, x⁆ (D y) = B ⁅x, D y⁆ z :=
    (hBinv.apply_lie_cyclic hBs (D y) z x).trans (hBinv.apply_lie_cyclic hBs x (D y) z)
  rw [h1, h2, h3, hc1, hc2]; abel

/-- For a symmetric Lie-invariant bilinear form `B` and an alternating `B`-skew Lie derivation `D`,
the bilinear form `(x, y) ↦ B (D x) y` is alternating. -/
theorem isAlt_bilinDeriv (B : LinearMap.BilinForm R L) (D : LieDerivation R L L)
    (hD : D.IsAltBilinSkew B) : (B.compl₁₂ D.toLinearMap LinearMap.id).IsAlt := fun x ↦ by
  simpa using LieDerivation.isAltBilinSkew_iff.mp hD x

/-- The *deformed bilinear form* `B_f(x, y) = B (f x) (f y)` obtained by pulling back `B` along a
linear endomorphism `f`. -/
def deformedMetric (B : LinearMap.BilinForm R L) (f : L →ₗ[R] L) : LinearMap.BilinForm R L :=
  B.compl₁₂ f f

/-- Definitional unfolding of `LinearMap.BilinForm.deformedMetric`. -/
theorem deformedMetric_def (B : LinearMap.BilinForm R L) (f : L →ₗ[R] L) :
    B.deformedMetric f = B.compl₁₂ f f := by rfl

@[simp, grind =]
theorem deformedMetric_apply (B : LinearMap.BilinForm R L) (f : L →ₗ[R] L) (x y : L) :
    B.deformedMetric f x y = B (f x) (f y) := by rfl

/-- Pulling back a symmetric bilinear form yields a symmetric bilinear form. -/
theorem isSymm_deformedMetric {B : LinearMap.BilinForm R L} (hBs : B.IsSymm) (f : L →ₗ[R] L) :
    (B.deformedMetric f).IsSymm :=
  BilinForm.isSymm_iff.mpr (LinearMap.isSymm_iff_eq_flip.mpr (LinearMap.ext fun x ↦
    LinearMap.ext fun y ↦ hBs.eq (f x) (f y)))

/-- Pulling back a nondegenerate bilinear form along a bijective linear endomorphism preserves
nondegeneracy. -/
theorem nondegenerate_deformedMetric {B : LinearMap.BilinForm R L} (hB : B.Nondegenerate)
    {f : L →ₗ[R] L} (hf : Function.Bijective f) : (B.deformedMetric f).Nondegenerate := by
  refine ⟨fun x hx ↦ hf.1 ?_, fun y hy ↦ hf.1 ?_⟩
  · rw [map_zero]; refine hB.1 (f x) fun w ↦ ?_; obtain ⟨y, rfl⟩ := hf.2 w; exact hx y
  · rw [map_zero]; refine hB.2 (f y) fun w ↦ ?_; obtain ⟨x, rfl⟩ := hf.2 w; exact hy x

/-- Left-multiplication skew-symmetry for Chu's product with respect to `B.deformedMetric f`. -/
theorem deformedMetric_leftMul_skew {B ω : LinearMap.BilinForm R L} (hBs : B.IsSymm)
    (hBinv : B.lieInvariant L) {f : L →ₗ[R] L} (hf : ∀ u v, B (f u) v = ω u v)
    {mul : L → L → L} (hchu : ∀ x y z, ω (mul x y) z = -ω y ⁅x, z⁆) (x y z : L) :
    B.deformedMetric f (mul x y) z + B.deformedMetric f y (mul x z) = 0 := by
  simp only [deformedMetric_apply]
  rw [hf (mul x y) (f z), hchu x y (f z), ← hf y ⁅x, f z⁆, hBs.eq (f y) (f (mul x z)),
    hf (mul x z) (f y), hchu x z (f y), ← hf z ⁅x, f y⁆, hBs.eq (f y) ⁅x, f z⁆,
    hBinv x (f z) (f y), neg_neg]
  abel

/-- Lie-admissibility of Chu's product: if `ω` is an alternating left-separating Lie $2$-cocycle
and `mul` satisfies Chu's identity `ω (mul x y) z = -ω y [x, z]`, then
`mul x y - mul y x = [x, y]`. -/
theorem sub_eq_lie_of_chu {ω : LinearMap.BilinForm R L} (hωa : ω.IsAlt)
    (hωsep : ω.SeparatingLeft) (hωc : ω.IsLieTwoCocycle) {mul : L → L → L}
    (hchu : ∀ x y z, ω (mul x y) z = -ω y ⁅x, z⁆) (x y : L) :
    mul x y - mul y x = ⁅x, y⁆ := by
  refine sub_eq_zero.mp (hωsep (mul x y - mul y x - ⁅x, y⁆) fun z ↦ ?_)
  simp only [map_sub, LinearMap.sub_apply, hchu]
  have h1 : -ω y ⁅x, z⁆ = ω ⁅x, z⁆ y := hωa.neg_eq y ⁅x, z⁆
  have h2 : ω x ⁅y, z⁆ = -ω ⁅y, z⁆ x := (hωa.neg_eq ⁅y, z⁆ x).symm
  have h3 : ω ⁅x, z⁆ y = -ω ⁅z, x⁆ y := by rw [← lie_skew x z, map_neg, LinearMap.neg_apply]
  rw [h1, sub_neg_eq_add, h2, h3]
  have hsum : -ω ⁅z, x⁆ y + -ω ⁅y, z⁆ x - ω ⁅x, y⁆ z = -(ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y) := by
    abel
  rw [hsum, hωc x y z, neg_zero]

/-- **Koszul's formula** (in $2$-scaled characteristic-free form): for any symmetric bilinear form
`g` and Lie-admissible product `mul` whose left multiplications are `g`-skew,
`2 • g (mul x y) z = g [x, y] z + g [z, x] y + g [z, y] x`. -/
theorem two_nsmul_apply_leftMul_eq_koszul {g : LinearMap.BilinForm R L} (hg : g.IsSymm)
    {mul : L → L → L} (hlie : ∀ x y, mul x y - mul y x = ⁅x, y⁆)
    (hskew : ∀ x y z, g (mul x y) z + g y (mul x z) = 0) (x y z : L) :
    2 • g (mul x y) z = g ⁅x, y⁆ z + g ⁅z, x⁆ y + g ⁅z, y⁆ x := by
  rw [← hlie x y, ← hlie z x, ← hlie z y]; simp only [map_sub, LinearMap.sub_apply]
  have hxy : g (mul y x) z + g (mul y z) x = 0 := by rw [hg.eq (mul y z) x]; exact hskew y x z
  have hzx : g (mul z x) y + g (mul z y) x = 0 := by rw [hg.eq (mul z y) x]; exact hskew z x y
  have hxz : g (mul x z) y = -g (mul x y) z := by
    rw [hg.eq (mul x z) y]; exact eq_neg_of_add_eq_zero_right (hskew x y z)
  rw [two_nsmul]
  have hrel :
      g (mul x y) z - g (mul y x) z + (g (mul z x) y - g (mul x z) y) +
        (g (mul z y) x - g (mul y z) x) =
      g (mul x y) z - g (mul x z) y + (g (mul z x) y + g (mul z y) x) -
        (g (mul y x) z + g (mul y z) x) := by abel
  rw [hrel, hxz, hzx, hxy]; abel

end LieTwoCocycle

section SymplecticQuadratic

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- Unique linear endomorphism `D` satisfying `B (D x) y = ω x y`. -/
noncomputable def sympQuadDeriv (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (ω : LinearMap.BilinForm K L) : L →ₗ[K] L :=
  ω.symmCompOfNondegenerate B hB

/-- Definitional unfolding of `LinearMap.BilinForm.sympQuadDeriv`. -/
theorem sympQuadDeriv_def (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (ω : LinearMap.BilinForm K L) :
    sympQuadDeriv B hB ω = ω.symmCompOfNondegenerate B hB := by rfl

@[simp, grind =]
theorem bilin_sympQuadDeriv_apply (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (ω : LinearMap.BilinForm K L) (x y : L) : B (sympQuadDeriv B hB ω x) y = ω x y :=
  ω.symmCompOfNondegenerate_left_apply hB y x

/-- The canonical Lie derivation `D` associated to a symplectic quadratic Lie algebra `(L, B, ω)`
via `B (D x) y = ω x y`. -/
noncomputable def sympQuadLieDerivation (B : LinearMap.BilinForm K L) (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hBinv : B.lieInvariant L)
    (ω : LinearMap.BilinForm K L) (hωa : ω.IsAlt) (hωc : ω.IsLieTwoCocycle) :
    LieDerivation K L L where
  toLinearMap := sympQuadDeriv B hB ω
  leibniz' x y := by
    refine sub_eq_zero.mp (hB.1 _ fun z ↦ ?_)
    simp only [map_sub, LinearMap.sub_apply, bilin_sympQuadDeriv_apply]
    have h1 : B ⁅x, sympQuadDeriv B hB ω y⁆ z = -ω ⁅z, x⁆ y := by
      have hcyc : B ⁅x, sympQuadDeriv B hB ω y⁆ z = B ⁅z, x⁆ (sympQuadDeriv B hB ω y) :=
        ((hBinv.apply_lie_cyclic hBs (sympQuadDeriv B hB ω y) z x).trans
          (hBinv.apply_lie_cyclic hBs x (sympQuadDeriv B hB ω y) z)).symm
      rw [hcyc, hBs.eq ⁅z, x⁆ (sympQuadDeriv B hB ω y), bilin_sympQuadDeriv_apply]
      exact (hωa.neg_eq ⁅z, x⁆ y).symm
    have h2 : B ⁅y, sympQuadDeriv B hB ω x⁆ z = ω ⁅y, z⁆ x := by
      have hcyc : B ⁅y, sympQuadDeriv B hB ω x⁆ z = B ⁅z, y⁆ (sympQuadDeriv B hB ω x) :=
        ((hBinv.apply_lie_cyclic hBs (sympQuadDeriv B hB ω x) z y).trans
          (hBinv.apply_lie_cyclic hBs y (sympQuadDeriv B hB ω x) z)).symm
      rw [hcyc, hBs.eq ⁅z, y⁆ (sympQuadDeriv B hB ω x), bilin_sympQuadDeriv_apply,
        ← lie_skew y z, map_neg, LinearMap.neg_apply]
      exact (hωa.neg_eq ⁅z, y⁆ x).symm
    rw [h1, h2]
    have hgoal : ω ⁅x, y⁆ z - (-ω ⁅z, x⁆ y - ω ⁅y, z⁆ x) =
        ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y := by abel
    rw [hgoal, hωc x y z]

@[simp, grind =]
theorem coe_sympQuadLieDerivation_toLinearMap (B : LinearMap.BilinForm K L) (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hBinv : B.lieInvariant L)
    (ω : LinearMap.BilinForm K L) (hωa : ω.IsAlt) (hωc : ω.IsLieTwoCocycle) :
    (sympQuadLieDerivation B hBs hB hBinv ω hωa hωc).toLinearMap = sympQuadDeriv B hB ω := by rfl

@[simp, grind =]
theorem bilin_sympQuadLieDerivation_apply (B : LinearMap.BilinForm K L) (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hBinv : B.lieInvariant L)
    (ω : LinearMap.BilinForm K L) (hωa : ω.IsAlt) (hωc : ω.IsLieTwoCocycle) (x y : L) :
    B (sympQuadLieDerivation B hBs hB hBinv ω hωa hωc x) y = ω x y :=
  bilin_sympQuadDeriv_apply B hB ω x y

/-- `sympQuadLieDerivation` is alternating `B`-skew. -/
theorem isAltBilinSkew_sympQuadLieDerivation (B : LinearMap.BilinForm K L) (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hBinv : B.lieInvariant L)
    (ω : LinearMap.BilinForm K L) (hωa : ω.IsAlt) (hωc : ω.IsLieTwoCocycle) :
    (sympQuadLieDerivation B hBs hB hBinv ω hωa hωc).IsAltBilinSkew B := by
  rw [LieDerivation.isAltBilinSkew_iff]
  intro x; rw [bilin_sympQuadLieDerivation_apply]; exact hωa.self_eq_zero x

/-- `sympQuadLieDerivation` is `B`-skew. -/
theorem isBilinSkew_sympQuadLieDerivation (B : LinearMap.BilinForm K L) (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hBinv : B.lieInvariant L)
    (ω : LinearMap.BilinForm K L) (hωa : ω.IsAlt) (hωc : ω.IsLieTwoCocycle) :
    (sympQuadLieDerivation B hBs hB hBinv ω hωa hωc).IsBilinSkew B :=
  (isAltBilinSkew_sympQuadLieDerivation B hBs hB hBinv ω hωa hωc).isBilinSkew hBs

/-- When `ω` is nondegenerate, `sympQuadLieDerivation` is bijective. -/
theorem bijective_sympQuadLieDerivation (B : LinearMap.BilinForm K L) (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hBinv : B.lieInvariant L)
    (ω : LinearMap.BilinForm K L) (hωa : ω.IsAlt) (hω : ω.Nondegenerate)
    (hωc : ω.IsLieTwoCocycle) :
    Function.Bijective (sympQuadLieDerivation B hBs hB hBinv ω hωa hωc) := by
  have heq : (sympQuadLieDerivation B hBs hB hBinv ω hωa hωc : L → L) =
      ((ω.toDual hω).trans (B.toDual hB).symm) := funext fun _ ↦ rfl
  rw [heq]; exact ((ω.toDual hω).trans (B.toDual hB).symm).bijective

/-- `[BBM]` Koszul formula for the deformed metric of a symplectic quadratic Lie algebra `(L, B, ω)`
and any product satisfying Chu's identity. -/
theorem two_nsmul_deformedMetric_sympQuad_eq_koszul (B : LinearMap.BilinForm K L) (hBs : B.IsSymm)
    (hB : B.Nondegenerate) (hBinv : B.lieInvariant L)
    (ω : LinearMap.BilinForm K L) (hωa : ω.IsAlt) (hω : ω.Nondegenerate)
    (hωc : ω.IsLieTwoCocycle) {mul : L → L → L}
    (hchu : ∀ x y z, ω (mul x y) z = -ω y ⁅x, z⁆) (x y z : L) :
    let D := sympQuadLieDerivation B hBs hB hBinv ω hωa hωc
    2 • B.deformedMetric D.toLinearMap (mul x y) z =
      B.deformedMetric D.toLinearMap ⁅x, y⁆ z +
      B.deformedMetric D.toLinearMap ⁅z, x⁆ y +
      B.deformedMetric D.toLinearMap ⁅z, y⁆ x :=
  two_nsmul_apply_leftMul_eq_koszul (isSymm_deformedMetric hBs _)
    (sub_eq_lie_of_chu hωa hω.1 hωc hchu)
    (deformedMetric_leftMul_skew hBs hBinv (bilin_sympQuadLieDerivation_apply B hBs hB hBinv ω
      hωa hωc) hchu)
    x y z

end SymplecticQuadratic
end LinearMap.BilinForm

namespace LieAlgebra

/-- **`[BBM]` nilpotency theorem**: every finite-dimensional symplectic quadratic Lie algebra over a
field of characteristic zero is nilpotent. -/
theorem isNilpotent_of_symplecticQuadratic {K L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (B : LinearMap.BilinForm K L) (hBs : B.IsSymm) (hB : B.Nondegenerate)
    (hBinv : B.lieInvariant L) (ω : LinearMap.BilinForm K L) (hωa : ω.IsAlt)
    (hω : ω.Nondegenerate) (hωc : ω.IsLieTwoCocycle) : LieRing.IsNilpotent L :=
  isNilpotent_of_bijective_lieDerivation
    (LinearMap.BilinForm.sympQuadLieDerivation B hBs hB hBinv ω hωa hωc)
    (LinearMap.BilinForm.bijective_sympQuadLieDerivation B hBs hB hBinv ω hωa hω hωc)

end LieAlgebra

/-! ### Part 4: Symplectic Quadratic Lift to `LieAlgebra.Cotangent R T` and Witnesses -/

namespace LieAlgebra.Cotangent

section Lift

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R T : Type*} [CommRing R] [LieRing T] [LieAlgebra R T]

/-- Lift of a Lie derivation `δ : LieDerivation R T T` to a Lie derivation on `Cotangent R T`,
acting by `(α, x) ↦ (-α ∘ δ, δ x)`. -/
def liftDeriv (δ : LieDerivation R T T) :
    LieDerivation R (Cotangent R T) (Cotangent R T) where
  toFun u := ⟨-(u.dual.comp δ.toLinearMap), PUnit.unit, δ u.act⟩
  map_add' u v := by
    ext : 1
    · exact LinearMap.ext fun t ↦ neg_add (u.dual (δ t)) (v.dual (δ t))
    · rfl
    · exact map_add δ u.act v.act
  map_smul' r u := by
    ext : 1
    · exact LinearMap.ext fun t ↦ (mul_neg r (u.dual (δ t))).symm
    · rfl
    · exact map_smul δ r u.act
  leibniz' u v := by
    ext : 1
    · refine LinearMap.ext fun t ↦ ?_
      change -(⁅u, v⁆.dual (δ t)) =
        (⁅u, (⟨-(v.dual.comp δ.toLinearMap), PUnit.unit, δ v.act⟩ : Cotangent R T)⁆ -
          ⁅v, (⟨-(u.dual.comp δ.toLinearMap), PUnit.unit, δ u.act⟩ : Cotangent R T)⁆).dual t
      rw [DoubleExtension.lie_dual, DoubleExtension.sub_dual, DoubleExtension.lie_dual,
        DoubleExtension.lie_dual]
      simp only [LinearMap.add_apply, LinearMap.sub_apply, DoubleExtension.derivCocycle_apply,
        LinearMap.zero_apply, Submodule.coe_zero, add_zero, Module.Dual.lie_apply,
        LinearMap.neg_apply, LinearMap.comp_apply, LieDerivation.coeFn_coe]
      have h1 : δ ⁅u.act, t⁆ = ⁅u.act, δ t⁆ - ⁅t, δ u.act⁆ := δ.apply_lie_eq_sub u.act t
      have h2 : δ ⁅v.act, t⁆ = ⁅v.act, δ t⁆ - ⁅t, δ v.act⁆ := δ.apply_lie_eq_sub v.act t
      rw [h1, h2, ← lie_skew (δ u.act) t, ← lie_skew (δ v.act) t, map_sub, map_sub, map_neg,
        map_neg]
      abel
    · rfl
    · change δ ⁅u, v⁆.act = ⁅u.act, δ v.act⁆ - ⁅v.act, δ u.act⁆
      rw [DoubleExtension.lie_act, δ.apply_lie_eq_sub]

@[simp, grind =] theorem liftDeriv_dual (δ : LieDerivation R T T) (u : Cotangent R T) :
    (liftDeriv δ u).dual = -(u.dual.comp δ.toLinearMap) := by rfl

@[simp, grind =] theorem liftDeriv_act (δ : LieDerivation R T T) (u : Cotangent R T) :
    (liftDeriv δ u).act = δ u.act := by rfl

/-- `liftDeriv δ` is alternating `Cotangent.bilinForm R T`-skew in every characteristic. -/
theorem isAltBilinSkew_liftDeriv (δ : LieDerivation R T T) :
    (liftDeriv δ).IsAltBilinSkew (bilinForm R T) := by
  rw [LieDerivation.isAltBilinSkew_iff]; intro u; rw [bilinForm_apply]; simp

/-- `liftDeriv δ` is `Cotangent.bilinForm R T`-skew in every characteristic. -/
theorem isBilinSkew_liftDeriv (δ : LieDerivation R T T) :
    (liftDeriv δ).IsBilinSkew (bilinForm R T) :=
  (isAltBilinSkew_liftDeriv δ).isBilinSkew (DoubleExtension.isSymm_bilinForm _ _)

/-- If `δ` is bijective, its cotangent lift `liftDeriv δ` is bijective. -/
theorem bijective_liftDeriv {δ : LieDerivation R T T} (hδ : Function.Bijective δ) :
    Function.Bijective (liftDeriv δ) := by
  let e : T ≃ₗ[R] T := LinearEquiv.ofBijective δ.toLinearMap hδ
  let inv : Cotangent R T → Cotangent R T :=
    fun u ↦ ⟨-(u.dual.comp e.symm.toLinearMap), PUnit.unit, e.symm u.act⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun u ↦ ?_, fun u ↦ ?_⟩
  · ext : 1
    · exact LinearMap.ext fun t ↦ by
        change -(-u.dual (e (e.symm t))) = u.dual t; rw [e.apply_symm_apply, neg_neg]
    · rfl
    · exact e.symm_apply_apply u.act
  · ext : 1
    · exact LinearMap.ext fun t ↦ by
        change -(-u.dual (e.symm (e t))) = u.dual t; rw [e.symm_apply_apply, neg_neg]
    · rfl
    · exact e.apply_symm_apply u.act

/-- The canonical alternating bilinear $2$-cocycle `ω_δ(u, v) = B(liftDeriv δ u, v)` on
`Cotangent R T`. -/
def liftOmega (δ : LieDerivation R T T) : LinearMap.BilinForm R (Cotangent R T) :=
  (bilinForm R T).compl₁₂ (liftDeriv δ).toLinearMap LinearMap.id

/-- Definitional unfolding of `LieAlgebra.Cotangent.liftOmega`. -/
theorem liftOmega_def (δ : LieDerivation R T T) :
    liftOmega δ = (bilinForm R T).compl₁₂ (liftDeriv δ).toLinearMap LinearMap.id := by rfl

/-- Unfolding `liftOmega δ u v` via `bilinForm R T (liftDeriv δ u) v`. -/
theorem liftOmega_eq_bilinForm_liftDeriv (δ : LieDerivation R T T)
    (u v : Cotangent R T) : liftOmega δ u v = bilinForm R T (liftDeriv δ u) v := by rfl

@[simp, grind =] theorem liftOmega_apply (δ : LieDerivation R T T) (u v : Cotangent R T) :
    liftOmega δ u v = v.dual (δ u.act) - u.dual (δ v.act) := by
  rw [liftOmega_eq_bilinForm_liftDeriv, bilinForm_apply]; simp [sub_eq_neg_add]

/-- `liftOmega δ` is alternating in every characteristic. -/
theorem isAlt_liftOmega (δ : LieDerivation R T T) : (liftOmega δ).IsAlt :=
  LinearMap.BilinForm.isAlt_bilinDeriv (bilinForm R T) (liftDeriv δ) (isAltBilinSkew_liftDeriv δ)

/-- `liftOmega δ` is a Lie $2$-cocycle on `Cotangent R T`. -/
theorem isLieTwoCocycle_liftOmega (δ : LieDerivation R T T) : (liftOmega δ).IsLieTwoCocycle :=
  LinearMap.BilinForm.isLieTwoCocycle_bilinDeriv (bilinForm R T)
    (DoubleExtension.isSymm_bilinForm _ _) (DoubleExtension.lieInvariant_bilinForm _ _)
    (liftDeriv δ) (isBilinSkew_liftDeriv δ)

/-- When `T` is a projective `R`-module and `δ` is bijective, `liftOmega δ` is nondegenerate. -/
theorem nondegenerate_liftOmega [Module.Projective R T] {δ : LieDerivation R T T}
    (hδ : Function.Bijective δ) : (liftOmega δ).Nondegenerate := by
  have hB : (bilinForm R T).Nondegenerate := nondegenerate_bilinForm
  have hD : Function.Bijective (liftDeriv δ) := bijective_liftDeriv hδ
  refine ⟨fun u hu ↦ hD.1 ?_, fun v hv ↦ ?_⟩
  · rw [map_zero]; exact hB.1 (liftDeriv δ u) fun v ↦ hu v
  · refine hB.2 v fun w ↦ ?_; obtain ⟨u, rfl⟩ := hD.2 w; exact hv u

end Lift

section Witnesses

open scoped TrivialLieModule
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Over any nontrivial commutative ring `R`, the identity derivation on the abelian Lie algebra
`TrivialLieModule R PUnit.{1} R` lifts to a nontrivial symplectic quadratic structure on its
cotangent Lie algebra `Cotangent R (TrivialLieModule R PUnit.{1} R)`. -/
theorem abelianLiftWitness (R : Type*) [CommRing R] [Nontrivial R] :
    let T := TrivialLieModule R PUnit.{1} R
    let δ : LieDerivation R T T :=
      { toLinearMap := LinearMap.id
        leibniz' := fun _ _ ↦ by simp [trivial_lie_zero] }
    Nontrivial (Cotangent R T) ∧ (liftOmega δ).IsAlt ∧ (liftOmega δ).IsLieTwoCocycle ∧
      (liftOmega δ).Nondegenerate ∧ Function.Bijective (liftDeriv δ) := by
  intro T δ
  have hδ : Function.Bijective δ := Function.bijective_id
  have hproj : Module.Projective R T :=
    Module.Projective.of_equiv (TrivialLieModule.equiv R PUnit.{1} R).symm
  refine ⟨?_, isAlt_liftOmega δ, isLieTwoCocycle_liftOmega δ,
    @nondegenerate_liftOmega R T _ _ _ hproj δ hδ, bijective_liftDeriv hδ⟩
  refine ⟨⟨⟨0, PUnit.unit, 0⟩, ⟨0, PUnit.unit, (TrivialLieModule.equiv R PUnit.{1} R).symm 1⟩, ?_⟩⟩
  intro h
  have hact := congrArg (fun u : Cotangent R T ↦ (TrivialLieModule.equiv R PUnit.{1} R) u.act) h
  simp at hact

/-- Negative sharpness witness: for the zero derivation `δ = 0` on any nontrivial Lie algebra `T`,
`liftOmega (0 : LieDerivation R T T)` is degenerate. -/
theorem not_nondegenerate_liftOmega_zero (R T : Type*) [CommRing R] [LieRing T] [LieAlgebra R T]
    [Nontrivial T] : ¬ (liftOmega (0 : LieDerivation R T T)).Nondegenerate := by
  intro hnd; obtain ⟨t, ht⟩ := exists_ne (0 : T)
  let u : Cotangent R T := ⟨0, PUnit.unit, t⟩
  exact ht (congrArg (fun z : Cotangent R T ↦ z.act) (hnd.1 u fun v ↦ by simp))

end Witnesses

end LieAlgebra.Cotangent
