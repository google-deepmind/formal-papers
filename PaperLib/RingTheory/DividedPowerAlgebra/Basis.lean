module

public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.LinearAlgebra.TensorPower.Pairing
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
public import TauCeti.LinearAlgebra.SymmetricPower.Coordinates
public import TauCeti.RingTheory.DividedPowerAlgebra.TensorPower

import PaperLib.Algebra.KoszulTateResolutions.DividedPowerShift
import PaperLib.LinearAlgebra.DirectSum.Basis
import PaperLib.RingTheory.Flat.Lazard
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.TensorProduct.Prod
import TauCeti.Algebra.DirectSum.Component
import TauCeti.Data.Finsupp.Multiset
import TauCeti.RingTheory.DividedPowerAlgebra.SymmetricTensor

/-!
# Monomial Bases, Projectivity, Colimits, Flatness, and Symmetric-Power Duality

Divided power monomial bases on free modules, rank formulas, projectivity, commutation with
nonempty directed colimits, Govorov–Lazard flatness and faithful flatness, and characteristic-free
duality between symmetric powers and homogeneous divided powers.

## Main declarations

- `DividedPowerAlgebra.dpMonomial`, `DividedPowerAlgebra.homogeneousBasis`,
  `DividedPowerAlgebra.basis`, `DividedPowerAlgebra.instFree`,
  `DividedPowerAlgebra.finrank_homogeneousSubmodule`,
  `DividedPowerAlgebra.instProjectiveHomogeneousSubmodule`, `DividedPowerAlgebra.instProjective`
- `DividedPowerAlgebra.directLimitAlgEquiv`, `DividedPowerAlgebra.directLimitLinearEquiv`,
  `DividedPowerAlgebra.homogeneousDirectLimitLinearEquiv`,
  `DividedPowerAlgebra.directLimitRingEquiv`
- `DividedPowerAlgebra.instFlatHomogeneousSubmodule`, `DividedPowerAlgebra.instFlat`,
  `DividedPowerAlgebra.instFaithfullyFlat`, `DividedPowerAlgebra.flat_tfae`,
  `DividedPowerAlgebra.faithfullyFlat_and_not_free_int_rat`,
  `DividedPowerAlgebra.not_flat_int_quot_two`
- `DividedPowerAlgebra.dualPairing`, `DividedPowerAlgebra.toSymmetricPowerDual`,
  `DividedPowerAlgebra.dualPairing_dualBasis_homogeneousBasis`,
  `DividedPowerAlgebra.symmetricPowerDualEquiv`, `DividedPowerAlgebra.dualEquivSymmetricPower`
-/

public section

open Module CategoryTheory
open scoped TensorProduct DirectSum

namespace DividedPowerAlgebra

section MonomialBasis
universe u v w
variable {R : Type u} [CommSemiring R] {M : Type v} [AddCommMonoid M] [Module R M]

/-- Divided power monomial `∏_{i ∈ supp(k)} dp R (k i) (v i)` in `DividedPowerAlgebra R M`. -/
noncomputable def dpMonomial {ι : Type w} (v : ι → M) (k : ι →₀ ℕ) : DividedPowerAlgebra R M :=
  k.prod fun i n ↦ dp R n (v i)

theorem dpMonomial_def {ι : Type w} (v : ι → M) (k : ι →₀ ℕ) :
    dpMonomial (R := R) v k = k.prod fun i n ↦ dp R n (v i) := by rfl

@[simp, grind =] theorem dpMonomial_zero {ι : Type w} (v : ι → M) :
    dpMonomial (R := R) v 0 = 1 := by rw [dpMonomial_def, Finsupp.prod_zero_index]

@[simp, grind =] theorem dpMonomial_single {ι : Type w} (v : ι → M) (i : ι) (n : ℕ) :
    dpMonomial (R := R) v (Finsupp.single i n) = dp R n (v i) := by
  rw [dpMonomial_def, Finsupp.prod_single_index (h := fun j m ↦ dp R m (v j)) dp_zero]

/-- `dpMonomial v k` belongs to the homogeneous piece of degree `k.degree`. -/
theorem dpMonomial_mem_homogeneousSubmodule {ι : Type w} (v : ι → M) (k : ι →₀ ℕ) :
    dpMonomial (R := R) v k ∈ homogeneousSubmodule (R := R) (M := M) k.degree := by
  rw [dpMonomial_def, Finsupp.prod]
  exact prod_dp_mem_homogeneousSubmodule_of_sum_finset_eq k.support v k rfl

private theorem dpMonomial_mem_homogeneousSubmodule_of_degree_eq {ι : Type w} (v : ι → M) {d : ℕ}
    (k : ι →₀ ℕ) (hk : k.degree = d) :
    dpMonomial (R := R) v k ∈ homogeneousSubmodule (R := R) (M := M) d :=
  hk ▸ dpMonomial_mem_homogeneousSubmodule v k

private theorem toTensorPower_dpMonomial_eq_sum {ι : Type w} [DecidableEq ι] (v : ι → M) {d : ℕ}
    (k : {k : ι →₀ ℕ // k.degree = d}) :
    toTensorPower d ⟨dpMonomial (R := R) v k.val,
        dpMonomial_mem_homogeneousSubmodule_of_degree_eq v k.val k.property⟩ =
      ∑ w ∈ (Fintype.piFinset fun _ : Fin d ↦ k.val.support).filter
          (fun w ↦ (∑ t, Finsupp.single (w t) 1 : ι →₀ ℕ) = k.val),
        PiTensorProduct.tprod R fun t ↦ v (w t) := by
  have hsub : (⟨dpMonomial (R := R) v k.val,
      dpMonomial_mem_homogeneousSubmodule_of_degree_eq v k.val k.property⟩ :
        homogeneousSubmodule (R := R) (M := M) d) =
      ⟨∏ j ∈ k.val.support, dp R (k.val j) (v j),
        prod_dp_mem_homogeneousSubmodule_of_sum_finset_eq k.val.support v k.val k.property⟩ :=
    Subtype.ext rfl
  rw [hsub, toTensorPower_prod_dp_eq_sum_tprod d k.val.support v k.val Finset.Subset.rfl k.property]

private lemma count_sym_eq_finsupp_iff {ι : Type w} {d : ℕ} (s : Sym ι d)
    (k : {k : ι →₀ ℕ // k.degree = d}) (hsk : Sym.equivFinsuppDegree ι d s = k) (w : Fin d → ι) :
    Sym.ofFn w = s ↔ (∑ t, Finsupp.single (w t) 1 : ι →₀ ℕ) = k.val := by
  classical
  have hs : (k : ι →₀ ℕ) = Multiset.toFinsupp (s : Multiset ι) := by
    rw [← hsk, Sym.coe_equivFinsuppDegree_apply]
  refine ⟨fun hw ↦ Finsupp.ext fun i ↦ ?_, fun hw ↦ (Sym.equivFinsuppDegree ι d).injective ?_⟩
  · rw [Finsupp.sum_single_one_apply, Nat.cast_id, hs, Multiset.toFinsupp_apply, ← hw,
      Sym.count_coe_ofFn]
  · rw [hsk]; apply Subtype.ext; rw [Sym.coe_equivFinsuppDegree_apply]; ext i
    rw [Multiset.toFinsupp_apply, Sym.count_coe_ofFn, ← hw, Finsupp.sum_single_one_apply,
      Nat.cast_id]

private noncomputable def symmetricTensorsDegBasis {ι : Type w} (b : Module.Basis ι R M) (d : ℕ) :
    Module.Basis {k : ι →₀ ℕ // k.degree = d} R (TensorPower.symmetricTensors R M d) := by
  classical
  let B : Module.Basis (Fin d → ι) R (⨂[R]^d M) := Basis.piTensorProduct fun _ ↦ b
  let fib (s : Sym ι d) : Finset (Fin d → ι) :=
    (Fintype.piFinset fun _ : Fin d ↦ (s : Multiset ι).toFinset).filter fun w ↦ Sym.ofFn w = s
  have hfib : ∀ (s : Sym ι d) (w : Fin d → ι), w ∈ fib s ↔ Sym.ofFn w = s := fun s w ↦ by
    simp only [fib, Finset.mem_filter, Fintype.mem_piFinset, Multiset.mem_toFinset, Sym.mem_coe,
      and_iff_right_iff_imp]
    intro hw t; rw [← hw]; exact Sym.mem_ofFn.mpr ⟨t, rfl⟩
  have hcoord : ∀ (s : Sym ι d) (w : Fin d → ι),
      B.repr (∑ u ∈ fib s, B u) w = if Sym.ofFn w = s then 1 else 0 := fun s w ↦ by
    simp only [map_sum, sum_apply, Module.Basis.repr_self, Finsupp.single_apply,
      Finset.sum_ite_eq, hfib]
  let vSym (s : Sym ι d) : TensorPower.symmetricTensors R M d :=
    ⟨∑ u ∈ fib s, B u, (TensorPower.mem_symmetricTensors_iff_repr b).mpr fun σ w ↦ by
      change B.repr (∑ u ∈ fib s, B u) (w ∘ σ) = B.repr (∑ u ∈ fib s, B u) w
      rw [hcoord, hcoord, Sym.ofFn_comp_perm]⟩
  refine (Module.Basis.mk (v := vSym) ?_ ?_).reindex (Sym.equivFinsuppDegree ι d)
  · rw [LinearIndependent]; intro l m hl; ext s
    obtain ⟨w, rfl⟩ := Sym.ofFn_surjective s
    have h0 := DFunLike.congr_fun (congrArg B.repr (congrArg Subtype.val hl)) w
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
      Submodule.coe_smul, map_sum, map_smul, sum_apply, smul_apply,
      vSym, Module.Basis.repr_self, Finsupp.single_apply, hfib,
      smul_eq_mul, mul_boole, Finset.sum_ite_eq] at h0
    rwa [ite_eq_left_iff.mpr fun hd ↦ (Finsupp.notMem_support_iff.mp hd).symm,
      ite_eq_left_iff.mpr fun hd ↦ (Finsupp.notMem_support_iff.mp hd).symm] at h0
  · rintro ⟨t, ht⟩ -
    let rep : Sym ι d → (Fin d → ι) := Function.surjInv Sym.ofFn_surjective
    suffices h : ⟨t, ht⟩ = ∑ s ∈ (B.repr t).support.image Sym.ofFn, B.repr t (rep s) • vSym s by
      rw [h]
      exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
    apply Subtype.ext; apply B.repr.injective; ext w
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, sum_apply,
      smul_apply, vSym, Module.Basis.repr_self, Finsupp.single_apply,
      hfib, smul_eq_mul, mul_boole, Finset.sum_ite_eq]
    split_ifs with hw
    · have hrep : Sym.ofFn (rep (Sym.ofFn w)) = Sym.ofFn w :=
        Function.surjInv_eq Sym.ofFn_surjective (Sym.ofFn w)
      obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp hrep.symm
      change B.repr t w = (Basis.piTensorProduct fun _ ↦ b).repr t (rep (Sym.ofFn w))
      rw [← hσ, (TensorPower.mem_symmetricTensors_iff_repr b).mp ht σ w]
    · exact Finsupp.notMem_support_iff.mp fun hmem ↦ hw (Finset.mem_image_of_mem _ hmem)

/-- Induced `R`-basis of `homogeneousSubmodule d` indexed by `{k : ι →₀ ℕ // k.degree = d}`. -/
noncomputable def homogeneousBasis {ι : Type w} (b : Module.Basis ι R M) (d : ℕ) :
    Module.Basis {k : ι →₀ ℕ // k.degree = d} R (homogeneousSubmodule (R := R) (M := M) d) := by
  have : Module.Free R M := Module.Free.of_basis b
  exact (symmetricTensorsDegBasis b d).map (symmetricTensorEquiv R M d).symm

@[simp, grind =] theorem coe_homogeneousBasis_apply {ι : Type w} (b : Module.Basis ι R M) (d : ℕ)
    (k : {k : ι →₀ ℕ // k.degree = d}) :
    (homogeneousBasis b d k : DividedPowerAlgebra R M) = dpMonomial b k.val := by
  classical
  have : Module.Free R M := Module.Free.of_basis b
  suffices h : homogeneousBasis b d k =
      ⟨dpMonomial b k.val, dpMonomial_mem_homogeneousSubmodule_of_degree_eq b k.val k.property⟩ from
    congrArg Subtype.val h
  apply (symmetricTensorEquiv R M d).injective
  have h1 : symmetricTensorEquiv R M d (homogeneousBasis b d k) =
      symmetricTensorsDegBasis b d k := by simp [homogeneousBasis]
  rw [h1]; apply Subtype.ext
  rw [symmetricTensorEquiv_apply, coe_symmetricTensorMap_apply, toTensorPower_dpMonomial_eq_sum]
  dsimp only [symmetricTensorsDegBasis]; rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
  let s : Sym ι d := (Sym.equivFinsuppDegree ι d).symm k
  have hsk : Sym.equivFinsuppDegree ι d s = k := (Sym.equivFinsuppDegree ι d).apply_symm_apply k
  have hs_fs : (s : Multiset ι).toFinset = k.val.support := by
    ext i
    have hi := DFunLike.congr_fun
      ((Sym.coe_equivFinsuppDegree_apply (ι := ι) d s).symm.trans (congrArg Subtype.val hsk)) i
    rw [Multiset.toFinsupp_apply] at hi
    rw [Multiset.mem_toFinset, Finsupp.mem_support_iff, ← hi, Multiset.count_ne_zero]
  have hset :
      (Fintype.piFinset fun _ : Fin d ↦ (s : Multiset ι).toFinset).filter
          (fun w ↦ Sym.ofFn w = s) =
        (Fintype.piFinset fun _ : Fin d ↦ k.val.support).filter
          (fun w ↦ (∑ t, Finsupp.single (w t) 1 : ι →₀ ℕ) = k.val) := by
    ext w
    simp only [Finset.mem_filter, Fintype.mem_piFinset, hs_fs, count_sym_eq_finsupp_iff s k hsk w]
  change ∑ u ∈ (Fintype.piFinset fun _ : Fin d ↦ (s : Multiset ι).toFinset).filter
      (fun w ↦ Sym.ofFn w = s), (Basis.piTensorProduct fun _ ↦ b) u = _
  rw [hset]
  exact Finset.sum_congr rfl fun _ _ ↦ Basis.piTensorProduct_apply _ _

private def sigmaDegreeEquiv (ι : Type*) : (Σ d : ℕ, {k : ι →₀ ℕ // k.degree = d}) ≃ (ι →₀ ℕ) :=
  ⟨fun p ↦ p.2.val, fun k ↦ ⟨k.degree, ⟨k, rfl⟩⟩, fun ⟨_, _, rfl⟩ ↦ rfl, fun _ ↦ rfl⟩

/-- Induced divided power monomial `R`-basis of `DividedPowerAlgebra R M` indexed by `ι →₀ ℕ`. -/
noncomputable def basis {ι : Type w} (b : Module.Basis ι R M) :
    Module.Basis (ι →₀ ℕ) R (DividedPowerAlgebra R M) :=
  ((DirectSum.basis fun d ↦ homogeneousBasis b d).map
    (DirectSum.decomposeLinearEquiv (homogeneousSubmodule (R := R) (M := M))).symm).reindex
    (sigmaDegreeEquiv ι)

@[simp, grind =] theorem basis_apply {ι : Type w} (b : Module.Basis ι R M) (k : ι →₀ ℕ) :
    basis b k = dpMonomial b k := by
  rw [basis, Module.Basis.reindex_apply, Module.Basis.map_apply, DirectSum.basis_apply]
  change DirectSum.coeLinearMap (homogeneousSubmodule (R := R) (M := M))
    (DirectSum.lof R ℕ (fun d ↦ homogeneousSubmodule (R := R) (M := M) d) k.degree
      (homogeneousBasis b k.degree ⟨k, rfl⟩)) = dpMonomial b k
  rw [DirectSum.coeLinearMap_lof, coe_homogeneousBasis_apply]

/-- If `M` is a free `R`-module, then `DividedPowerAlgebra R M` is a free `R`-module. -/
instance instFree [Module.Free R M] : Module.Free R (DividedPowerAlgebra R M) :=
  Module.Free.of_basis (basis (Module.Free.chooseBasis R M))

/-- If `M` is a finite free `R`-module, every `homogeneousSubmodule d` is finitely generated. -/
instance instFiniteHomogeneousSubmodule [Module.Free R M] [Module.Finite R M] (d : ℕ) :
    Module.Finite R (homogeneousSubmodule (R := R) (M := M) d) := by
  have : Finite {k : Module.Free.ChooseBasisIndex R M →₀ ℕ // k.degree = d} :=
    (Finsupp.finite_of_degree_eq d).to_subtype
  exact Module.Finite.of_basis (homogeneousBasis (Module.Free.chooseBasis R M) d)

/-- Over a nontrivial commutative semiring `R`, the `R`-rank of `homogeneousSubmodule d` on a
free `R`-module `M` equals `(Module.finrank R M).multichoose d`. -/
theorem finrank_homogeneousSubmodule [Nontrivial R] [Module.Free R M] (d : ℕ) :
    Module.finrank R (homogeneousSubmodule (R := R) (M := M) d) =
      (Module.finrank R M).multichoose d := by
  let b := Module.Free.chooseBasis R M
  rw [Module.finrank_eq_nat_card_basis (homogeneousBasis b d),
    ← Nat.card_congr (Sym.equivFinsuppDegree _ d), Sym.natCard_sym_eq_multichoose,
    Module.finrank_eq_nat_card_basis b]

/-- If `M` is a projective `R`-module, every `homogeneousSubmodule d` is projective over `R`. -/
instance instProjectiveHomogeneousSubmodule [Module.Projective R M] (d : ℕ) :
    Module.Projective R (homogeneousSubmodule (R := R) (M := M) d) := by
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective R M›
  refine Module.Projective.of_split (mapHomogeneousSubmodule s d)
    (mapHomogeneousSubmodule (Finsupp.linearCombination R id) d) ?_
  rw [mapHomogeneousSubmodule_comp, hs, mapHomogeneousSubmodule_id]

/-- If `M` is a projective `R`-module, `DividedPowerAlgebra R M` is projective over `R`. -/
instance instProjective [Module.Projective R M] : Module.Projective R (DividedPowerAlgebra R M) :=
  (DirectSum.projective_iff_of_decomposition _).mpr instProjectiveHomogeneousSubmodule

end MonomialBasis

section Colimits
universe u v w
variable {R : Type u} [CommSemiring R] {ι : Type v} [Preorder ι]

section DirectedSystem
variable {G : ι → Type w} [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)]
  {f : ∀ i j, i ≤ j → G i →ₗ[R] G j}

/-- Directed system of `R`-algebras `DividedPowerAlgebra R (G i)` induced by `(G, f)`. -/
instance instDirectedSystem [DirectedSystem G fun i j h ↦ f i j h] :
    DirectedSystem (fun i ↦ DividedPowerAlgebra R (G i)) (fun i j h ↦ ⇑(map R (f i j h))) where
  map_self i x := by
    rw [show f i i (le_refl i) = LinearMap.id from
      LinearMap.ext fun g ↦ DirectedSystem.map_self' f g, map_id, AlgHom.id_apply]
  map_map i j k hij hjk x := by
    rw [← AlgHom.comp_apply, ← map_comp,
      show (f j i hjk).comp (f k j hij) = f k i (hij.trans hjk) from
        LinearMap.ext fun g ↦ DirectedSystem.map_map' f hij hjk g]

/-- `LinearMap`-coercion form of `instDirectedSystem` for `Module.DirectLimit` compatibility. -/
instance instDirectedSystemToLinearMap [DirectedSystem G fun i j h ↦ f i j h] :
    DirectedSystem (fun i ↦ DividedPowerAlgebra R (G i))
      (fun i j h ↦ ⇑(map R (f i j h)).toLinearMap) := instDirectedSystem (R := R) (G := G) (f := f)

/-- `RingHom`-coercion form of `instDirectedSystem` for `Ring.DirectLimit` compatibility. -/
instance instDirectedSystemToRingHom [DirectedSystem G fun i j h ↦ f i j h] :
    DirectedSystem (fun i ↦ DividedPowerAlgebra R (G i))
      (fun i j h ↦ ⇑(map R (f i j h))) := instDirectedSystem (R := R) (G := G) (f := f)

/-- Directed system on `homogeneousSubmodule d` induced by `(G, f)`. -/
instance instDirectedSystemHomogeneousSubmodule [DirectedSystem G fun i j h ↦ f i j h] (d : ℕ) :
    DirectedSystem (fun i ↦ homogeneousSubmodule (R := R) (M := G i) d)
      (fun i j h ↦ ⇑(mapHomogeneousSubmodule (f i j h) d)) where
  map_self i x := by
    rw [show f i i (le_refl i) = LinearMap.id from
      LinearMap.ext fun g ↦ DirectedSystem.map_self' f g, mapHomogeneousSubmodule_id,
      LinearMap.id_apply]
  map_map i j k hij hjk x := by
    rw [← LinearMap.comp_apply, mapHomogeneousSubmodule_comp,
      show (f j i hjk).comp (f k j hij) = f k i (hij.trans hjk) from
        LinearMap.ext fun g ↦ DirectedSystem.map_map' f hij hjk g]

private lemma upperBound_of_fin [IsDirectedOrder ι] [Nonempty ι] {m : ℕ} (idx : Fin m → ι) :
    ∃ i₀ : ι, ∀ r : Fin m, idx r ≤ i₀ := by
  induction m with
  | zero => exact ⟨Classical.arbitrary ι, fun r ↦ r.elim0⟩
  | succ m ih =>
    obtain ⟨i₁, hi₁⟩ := ih (fun r ↦ idx r.castSucc)
    obtain ⟨i₀, hi₁₀, hlast⟩ := exists_ge_ge i₁ (idx (Fin.last m))
    exact ⟨i₀, Fin.lastCases hlast fun r ↦ (hi₁ r).trans hi₁₀⟩

private lemma of_comp_transition [DecidableEq ι] (G : ι → Type w) [∀ i, AddCommMonoid (G i)]
    [∀ i, Module R (G i)] (f : ∀ i j, i ≤ j → G i →ₗ[R] G j) (i j : ι) (hij : i ≤ j) :
    (Module.DirectLimit.of R ι G f j).comp (f i j hij) = Module.DirectLimit.of R ι G f i :=
  LinearMap.ext fun _ ↦ Module.DirectLimit.of_f

end DirectedSystem

section DirectLimitCommSemiring
variable [IsDirectedOrder ι] [Nonempty ι] [DecidableEq ι]
  (G : ι → Type w) [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)]
  (f : ∀ i j, i ≤ j → G i →ₗ[R] G j) [DirectedSystem G fun i j h ↦ f i j h]

private abbrev dpSys (i : ι) := DividedPowerAlgebra R (G i)

private noncomputable abbrev dpAlgMap (i j : ι) (h : i ≤ j) := map R (f i j h)

private noncomputable abbrev dpLinMap (i j : ι) (h : i ≤ j) := (map R (f i j h)).toLinearMap

private noncomputable abbrev homSys (d : ℕ) (i : ι) := ↥(homogeneousSubmodule (R := R) (M := G i) d)

private noncomputable abbrev homMap (d : ℕ) (i j : ι) (h : i ≤ j) :
    homSys (R := R) G d i →ₗ[R] homSys (R := R) G d j :=
  mapHomogeneousSubmodule (f i j h) d

private noncomputable def directLimitGenFun (nm : ℕ × Module.DirectLimit G f) :
    _root_.DirectLimit (dpSys (R := R) G) (dpAlgMap G f) :=
  _root_.DirectLimit.Algebra.of (dpSys G) (dpAlgMap G f)
    (Classical.choose (Module.DirectLimit.exists_of nm.2))
    (dp R nm.1 (Classical.choose (Classical.choose_spec (Module.DirectLimit.exists_of nm.2))))

private theorem directLimitGenFun_of (n : ℕ) (i : ι) (x : G i) :
    directLimitGenFun G f (n, Module.DirectLimit.of R ι G f i x) =
      _root_.DirectLimit.Algebra.of (dpSys G) (dpAlgMap G f) i (dp R n x) := by
  let z := Module.DirectLimit.of R ι G f i x
  let i₀ := Classical.choose (Module.DirectLimit.exists_of z)
  let x₀ := Classical.choose (Classical.choose_spec (Module.DirectLimit.exists_of z))
  have hx₀ : Module.DirectLimit.of R ι G f i₀ x₀ = z :=
    Classical.choose_spec (Classical.choose_spec (Module.DirectLimit.exists_of z))
  change _root_.DirectLimit.Algebra.of (dpSys G) (dpAlgMap G f) i₀ (dp R n x₀) = _
  obtain ⟨k, hi₀k, hik⟩ := exists_ge_ge i₀ i
  obtain ⟨m, hkm, hfm⟩ := Module.DirectLimit.exists_eq_of_of_eq
    (by rw [Module.DirectLimit.of_f, hx₀, Module.DirectLimit.of_f] :
      Module.DirectLimit.of R ι G f k (f i₀ k hi₀k x₀) =
        Module.DirectLimit.of R ι G f k (f i k hik x))
  rw [DirectedSystem.map_map' f hi₀k hkm, DirectedSystem.map_map' f hik hkm] at hfm
  rw [← _root_.DirectLimit.Algebra.of_f (G := dpSys G) (f := dpAlgMap G f) (hi₀k.trans hkm),
    ← _root_.DirectLimit.Algebra.of_f (G := dpSys G) (f := dpAlgMap G f) (hik.trans hkm),
    map_apply_dp, map_apply_dp, hfm]

/-- Canonical `R`-algebra isomorphism `DirectLimit (Γ_R(G i)) ≃ₐ[R] Γ_R(Module.DirectLimit G f)`. -/
noncomputable def directLimitAlgEquiv :
    _root_.DirectLimit (fun i ↦ DividedPowerAlgebra R (G i))
        (fun i j h ↦ map R (f i j h)) ≃ₐ[R]
      DividedPowerAlgebra R (Module.DirectLimit G f) :=
  let fwd := _root_.DirectLimit.Algebra.lift (dpSys G) (dpAlgMap G f) _
    (fun i ↦ map R (Module.DirectLimit.of R ι G f i))
    fun i j hij _ ↦ by rw [← AlgHom.comp_apply, ← map_comp, of_comp_transition G f i j hij]
  let inv := lift' (f := directLimitGenFun G f)
    (fun m ↦ by
      obtain ⟨i, x, rfl⟩ := Module.DirectLimit.exists_of m
      rw [directLimitGenFun_of, dp_zero, map_one])
    (fun n r m ↦ by
      obtain ⟨i, x, rfl⟩ := Module.DirectLimit.exists_of m
      rw [← map_smul, directLimitGenFun_of, directLimitGenFun_of, dp_smul, map_smul])
    (fun n p m ↦ by
      obtain ⟨i, x, rfl⟩ := Module.DirectLimit.exists_of m
      rw [directLimitGenFun_of, directLimitGenFun_of, directLimitGenFun_of, ← map_mul, dp_mul,
        map_nsmul])
    (fun n u v ↦ by
      obtain ⟨i, x, y, rfl, rfl⟩ := Module.DirectLimit.exists_of₂ u v
      rw [← map_add, directLimitGenFun_of, dp_add, map_sum]
      exact Finset.sum_congr rfl fun ⟨_, _⟩ _ ↦ by
        dsimp only; rw [map_mul, directLimitGenFun_of, directLimitGenFun_of])
  AlgEquiv.ofAlgHom fwd inv
    (algHom_ext fun n m ↦ by
      obtain ⟨i, x, rfl⟩ := Module.DirectLimit.exists_of m
      simp only [AlgHom.comp_apply, AlgHom.id_apply, inv, lift'_apply_dp, directLimitGenFun_of,
        fwd, _root_.DirectLimit.Algebra.lift_of, map_apply_dp])
    (_root_.DirectLimit.Algebra.hom_ext _ fun i ↦ algHom_ext fun n x ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, fwd, _root_.DirectLimit.Algebra.lift_of,
        map_apply_dp, inv, lift'_apply_dp, directLimitGenFun_of])

/-- Action of `DividedPowerAlgebra.directLimitAlgEquiv` on the canonical image from stage `i`. -/
@[grind =] theorem directLimitAlgEquiv_of (i : ι) (x : DividedPowerAlgebra R (G i)) :
    directLimitAlgEquiv G f
        (_root_.DirectLimit.Algebra.of (fun j ↦ DividedPowerAlgebra R (G j))
          (fun j k h ↦ map R (f j k h)) i x) =
      map R (Module.DirectLimit.of R ι G f i) x := by
  dsimp only [directLimitAlgEquiv]; rw [AlgEquiv.ofAlgHom_apply, _root_.DirectLimit.Algebra.lift_of]

@[simp] theorem directLimitAlgEquiv_mk (i : ι) (x : DividedPowerAlgebra R (G i)) :
    directLimitAlgEquiv G f (Quotient.mk _ ⟨i, x⟩) =
      map R (Module.DirectLimit.of R ι G f i) x :=
  directLimitAlgEquiv_of G f i x

@[simp, grind =] theorem directLimitAlgEquiv_symm_dp_of (n : ℕ) (i : ι) (x : G i) :
    (directLimitAlgEquiv G f).symm (dp R n (Module.DirectLimit.of R ι G f i x)) =
      _root_.DirectLimit.Algebra.of (fun j ↦ DividedPowerAlgebra R (G j))
        (fun j k h ↦ map R (f j k h)) i (dp R n x) :=
  (directLimitAlgEquiv G f).injective
    (by rw [AlgEquiv.apply_symm_apply, directLimitAlgEquiv_of, map_apply_dp])

/-- Canonical `R`-linear isomorphism `Module.DirectLimit (Γ_R(G i)) ≃ₗ[R] Γ_R(DirectLimit G f)`. -/
noncomputable def directLimitLinearEquiv :
    Module.DirectLimit (fun i ↦ DividedPowerAlgebra R (G i))
        (fun i j h ↦ (map R (f i j h)).toLinearMap) ≃ₗ[R]
      DividedPowerAlgebra R (Module.DirectLimit G f) :=
  let fwd := Module.DirectLimit.lift R ι (dpSys G) (dpLinMap G f)
    (fun i ↦ (map R (Module.DirectLimit.of R ι G f i)).toLinearMap) fun i j hij x ↦ by
      change map R (Module.DirectLimit.of R ι G f j) (map R (f i j hij) x) = _
      rw [← AlgHom.comp_apply, ← map_comp, of_comp_transition G f i j hij]; rfl
  let algToMod := _root_.DirectLimit.Module.lift R ι (dpSys G) (dpAlgMap G f)
    (Module.DirectLimit.of R ι (dpSys G) (dpLinMap G f)) fun _ _ _ _ ↦ Module.DirectLimit.of_f
  LinearEquiv.ofLinearMap fwd (algToMod.comp (directLimitAlgEquiv G f).symm.toLinearMap)
    (LinearMap.ext fun z ↦ by
      have hinv : ∀ w, fwd (algToMod w) = directLimitAlgEquiv G f w :=
        _root_.DirectLimit.induction _ fun i x ↦ by
          change fwd (Module.DirectLimit.of R ι (dpSys G) (dpLinMap G f) i x) = _
          rw [Module.DirectLimit.lift_of]; exact (directLimitAlgEquiv_of G f i x).symm
      exact (hinv ((directLimitAlgEquiv G f).symm z)).trans
        ((directLimitAlgEquiv G f).apply_symm_apply z))
    (Module.DirectLimit.hom_ext fun i ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, Module.DirectLimit.lift_of,
        AlgEquiv.toLinearMap_apply]
      have h1 : (directLimitAlgEquiv G f).symm (map R (Module.DirectLimit.of R ι G f i) x) =
          _root_.DirectLimit.Algebra.of (dpSys G) (dpAlgMap G f) i x :=
        (directLimitAlgEquiv G f).injective
          (by rw [AlgEquiv.apply_symm_apply, directLimitAlgEquiv_of])
      change algToMod
        ((directLimitAlgEquiv G f).symm (map R (Module.DirectLimit.of R ι G f i) x)) = _
      rw [h1]; rfl)

@[simp, grind =] theorem directLimitLinearEquiv_of (i : ι) (x : DividedPowerAlgebra R (G i)) :
    directLimitLinearEquiv G f
        (Module.DirectLimit.of R ι (fun j ↦ DividedPowerAlgebra R (G j))
          (fun j k h ↦ (map R (f j k h)).toLinearMap) i x) =
      map R (Module.DirectLimit.of R ι G f i) x := by
  dsimp only [directLimitLinearEquiv]; rw [LinearEquiv.coe_ofLinearMap, Module.DirectLimit.lift_of]
  rfl

@[simp, grind =] theorem directLimitLinearEquiv_symm_dp_of (n : ℕ) (i : ι) (x : G i) :
    (directLimitLinearEquiv G f).symm (dp R n (Module.DirectLimit.of R ι G f i x)) =
      Module.DirectLimit.of R ι (fun j ↦ DividedPowerAlgebra R (G j))
        (fun j k h ↦ (map R (f j k h)).toLinearMap) i (dp R n x) :=
  (directLimitLinearEquiv G f).injective
    (by rw [LinearEquiv.apply_symm_apply, directLimitLinearEquiv_of, map_apply_dp])

/-- Canonical `R`-linear isomorphism `DirectLimit (Γ^d_R(G i)) ≃ₗ[R] Γ^d_R(DirectLimit G f)`. -/
noncomputable def homogeneousDirectLimitLinearEquiv (d : ℕ) :
    Module.DirectLimit (fun i ↦ homogeneousSubmodule (R := R) (M := G i) d)
        (fun i j h ↦ mapHomogeneousSubmodule (f i j h) d) ≃ₗ[R]
      homogeneousSubmodule (R := R) (M := Module.DirectLimit G f) d :=
  let fwd := Module.DirectLimit.lift R ι (homSys (R := R) G d) (homMap (R := R) G f d)
    (fun i ↦ mapHomogeneousSubmodule (Module.DirectLimit.of R ι G f i) d) fun i j hij x ↦ by
      change mapHomogeneousSubmodule (Module.DirectLimit.of R ι G f j) d
        (mapHomogeneousSubmodule (f i j hij) d x) = _
      rw [← LinearMap.comp_apply, mapHomogeneousSubmodule_comp, of_comp_transition G f i j hij]
  let projColim : Module.DirectLimit (dpSys (R := R) G) (dpLinMap G f) →ₗ[R]
      Module.DirectLimit (homSys (R := R) G d) (homMap (R := R) G f d) :=
    Module.DirectLimit.map
      (fun i ↦ TauCeti.homogeneousProj (homogeneousSubmodule (R := R) (M := G i)) d)
      fun i j hij ↦ LinearMap.ext fun x ↦ Subtype.ext <| by
        change (TauCeti.homogeneousProj (homogeneousSubmodule (R := R) (M := G j)) d
            (map R (f i j hij) x) : DividedPowerAlgebra R (G j)) =
          (mapHomogeneousSubmodule (f i j hij) d
            (TauCeti.homogeneousProj (homogeneousSubmodule (R := R) (M := G i)) d x) :
            DividedPowerAlgebra R (G j))
        rw [TauCeti.homogeneousProj_apply, coe_mapHomogeneousSubmodule_apply,
          TauCeti.homogeneousProj_apply, coe_decompose_map]
  let inverse := projColim.comp ((directLimitLinearEquiv G f).symm.toLinearMap.comp
    (homogeneousSubmodule (R := R) (M := Module.DirectLimit G f) d).subtype)
  have hinv_map : ∀ (i : ι) (y : homSys (R := R) G d i),
      inverse (mapHomogeneousSubmodule (Module.DirectLimit.of R ι G f i) d y) =
        Module.DirectLimit.of R ι (homSys (R := R) G d) (homMap (R := R) G f d) i y := fun i y ↦ by
    simp only [inverse, LinearMap.comp_apply, Submodule.coe_subtype,
      coe_mapHomogeneousSubmodule_apply]
    have hsymm : (directLimitLinearEquiv G f).symm (map R (Module.DirectLimit.of R ι G f i) y.val) =
        Module.DirectLimit.of R ι (dpSys G) (dpLinMap G f) i y.val :=
      (directLimitLinearEquiv G f).injective
        (by rw [LinearEquiv.apply_symm_apply, directLimitLinearEquiv_of])
    change projColim ((directLimitLinearEquiv G f).symm
      (map R (Module.DirectLimit.of R ι G f i) y.val)) = _
    rw [hsymm]; dsimp only [projColim]; rw [Module.DirectLimit.map_apply_of]
    simpa only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.id_apply] using
      congrArg (Module.DirectLimit.of R ι (homSys (R := R) G d) (homMap (R := R) G f d) i)
        (DFunLike.congr_fun
          (TauCeti.homogeneousProj_comp_subtype (homogeneousSubmodule (R := R) (M := G i)) d) y)
  LinearEquiv.ofLinearMap fwd inverse
    (homogeneousSubmodule_ext_prod_dp fun m v k hk ↦ by
      choose idx xlift hxlift using fun r : Fin m ↦ Module.DirectLimit.exists_of (v r)
      obtain ⟨i₀, hi₀⟩ := upperBound_of_fin idx
      let v₀ : Fin m → G i₀ := fun r ↦ f (idx r) i₀ (hi₀ r) (xlift r)
      have hv₀ : ∀ r : Fin m, Module.DirectLimit.of R ι G f i₀ (v₀ r) = v r := fun r ↦ by
        dsimp only [v₀]; rw [Module.DirectLimit.of_f, hxlift]
      let y₀ : homSys (R := R) G d i₀ :=
        ⟨∏ r, dp R (k r) (v₀ r), prod_dp_mem_homogeneousSubmodule_of_sum_eq v₀ k hk⟩
      have hy : (⟨∏ r, dp R (k r) (v r), prod_dp_mem_homogeneousSubmodule_of_sum_eq v k hk⟩ :
          homogeneousSubmodule (R := R) (M := Module.DirectLimit G f) d) =
          mapHomogeneousSubmodule (Module.DirectLimit.of R ι G f i₀) d y₀ :=
        Subtype.ext (by
          simp only [coe_mapHomogeneousSubmodule_apply, y₀, map_prod, map_apply_dp, hv₀])
      rw [hy, LinearMap.comp_apply, LinearMap.id_apply, hinv_map]
      dsimp only [fwd]; rw [Module.DirectLimit.lift_of])
    (Module.DirectLimit.hom_ext fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, Module.DirectLimit.lift_of,
        hinv_map])

@[simp, grind =] theorem homogeneousDirectLimitLinearEquiv_of (d : ℕ) (i : ι)
    (x : homogeneousSubmodule (R := R) (M := G i) d) :
    homogeneousDirectLimitLinearEquiv G f d
        (Module.DirectLimit.of R ι (fun j ↦ homogeneousSubmodule (R := R) (M := G j) d)
          (fun j k h ↦ mapHomogeneousSubmodule (f j k h) d) i x) =
      mapHomogeneousSubmodule (Module.DirectLimit.of R ι G f i) d x := by
  dsimp only [homogeneousDirectLimitLinearEquiv]
  rw [LinearEquiv.coe_ofLinearMap, Module.DirectLimit.lift_of]

@[simp, grind =] theorem homogeneousDirectLimitLinearEquiv_symm_dp_of (d : ℕ) (i : ι) (x : G i) :
    (homogeneousDirectLimitLinearEquiv G f d).symm
        ⟨dp R d (Module.DirectLimit.of R ι G f i x), dp_mem_homogeneousSubmodule d _⟩ =
      Module.DirectLimit.of R ι (fun j ↦ homogeneousSubmodule (R := R) (M := G j) d)
        (fun j k h ↦ mapHomogeneousSubmodule (f j k h) d) i
        ⟨dp R d x, dp_mem_homogeneousSubmodule d x⟩ :=
  (homogeneousDirectLimitLinearEquiv G f d).injective (by
    rw [LinearEquiv.apply_symm_apply, homogeneousDirectLimitLinearEquiv_of,
      mapHomogeneousSubmodule_dp])

end DirectLimitCommSemiring

end Colimits

section RingDirectLimit
universe u v w
variable {R : Type u} [CommRing R] {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  [DecidableEq ι] (G : ι → Type w) [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)]
  (f : ∀ i j, i ≤ j → G i →ₗ[R] G j) [DirectedSystem G fun i j h ↦ f i j h]

private abbrev dpRingSys (i : ι) := DividedPowerAlgebra R (G i)

private noncomputable abbrev dpRingFn (i j : ι) (h : i ≤ j) := ⇑(map R (f i j h))

/-- Canonical ring isomorphism `Ring.DirectLimit (Γ_R(G i)) ≃+* Γ_R(Module.DirectLimit G f)`. -/
noncomputable def directLimitRingEquiv :
    Ring.DirectLimit (fun i ↦ DividedPowerAlgebra R (G i))
        (fun i j h ↦ ⇑(map R (f i j h))) ≃+*
      DividedPowerAlgebra R (Module.DirectLimit G f) :=
  let fwd := Ring.DirectLimit.lift (dpRingSys G) (dpRingFn G f) _
    (fun i ↦ (map R (Module.DirectLimit.of R ι G f i)).toRingHom) fun i j hij x ↦ by
      change map R (Module.DirectLimit.of R ι G f j) (map R (f i j hij) x) = _
      rw [← AlgHom.comp_apply, ← map_comp, of_comp_transition G f i j hij]; rfl
  let algToRing := _root_.DirectLimit.Ring.lift (dpRingSys G) (fun i j h ↦ map R (f i j h))
    (Ring.DirectLimit (dpRingSys G) (dpRingFn G f))
    (Ring.DirectLimit.of (dpRingSys G) (dpRingFn G f))
    fun _ _ hij x ↦ Ring.DirectLimit.of_f (f := dpRingFn G f) hij x
  RingEquiv.ofRingHom fwd (algToRing.comp (directLimitAlgEquiv G f).symm.toRingHom)
    (RingHom.ext fun z ↦ by
      have hinv : ∀ w, fwd (algToRing w) = directLimitAlgEquiv G f w :=
        _root_.DirectLimit.induction _ fun i x ↦ by
          change fwd (Ring.DirectLimit.of (dpRingSys G) (dpRingFn G f) i x) = _
          rw [Ring.DirectLimit.lift_of]; exact (directLimitAlgEquiv_of G f i x).symm
      exact (hinv ((directLimitAlgEquiv G f).symm z)).trans
        ((directLimitAlgEquiv G f).apply_symm_apply z))
    (Ring.DirectLimit.hom_ext _ fun i ↦ RingHom.ext fun x ↦ by
      simp only [RingHom.comp_apply, RingHom.id_apply, fwd, Ring.DirectLimit.lift_of]
      have h1 : (directLimitAlgEquiv G f).symm (map R (Module.DirectLimit.of R ι G f i) x) =
          _root_.DirectLimit.Algebra.of (dpRingSys G) (fun j k h ↦ map R (f j k h)) i x :=
        (directLimitAlgEquiv G f).injective
          (by rw [AlgEquiv.apply_symm_apply, directLimitAlgEquiv_of])
      change algToRing
        ((directLimitAlgEquiv G f).symm (map R (Module.DirectLimit.of R ι G f i) x)) = _
      rw [h1]; rfl)

@[simp, grind =] theorem directLimitRingEquiv_of (i : ι) (x : DividedPowerAlgebra R (G i)) :
    directLimitRingEquiv G f
        (Ring.DirectLimit.of (fun j ↦ DividedPowerAlgebra R (G j))
          (fun j k h ↦ ⇑(map R (f j k h))) i x) =
      map R (Module.DirectLimit.of R ι G f i) x := by
  dsimp only [directLimitRingEquiv]; rw [RingEquiv.ofRingHom_apply, Ring.DirectLimit.lift_of]; rfl

@[simp, grind =] theorem directLimitRingEquiv_symm_dp_of (n : ℕ) (i : ι) (x : G i) :
    (directLimitRingEquiv G f).symm (dp R n (Module.DirectLimit.of R ι G f i x)) =
      Ring.DirectLimit.of (fun j ↦ DividedPowerAlgebra R (G j))
        (fun j k h ↦ ⇑(map R (f j k h))) i (dp R n x) :=
  (directLimitRingEquiv G f).injective
    (by rw [RingEquiv.apply_symm_apply, directLimitRingEquiv_of, map_apply_dp])

end RingDirectLimit

section LazardFlatness
universe u v
variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- Over a commutative ring `R`, if `M` is flat over `R`, every `homogeneousSubmodule d` is flat. -/
instance instFlatHomogeneousSubmodule [Module.Flat R M] (d : ℕ) :
    Module.Flat R (homogeneousSubmodule (R := R) (M := M) d) := by
  classical
  let s : Module.FiniteFreePresentation R M ≌
      AsSmall.{max u v} (Module.FiniteFreePresentation R M) := AsSmall.equiv
  have : IsFiltered (AsSmall.{max u v} (Module.FiniteFreePresentation R M)) :=
    IsFiltered.of_equivalence s
  obtain ⟨α, hpo, hdir_rel, hne, F₀, hfinal₀⟩ :=
    IsFiltered.exists_directed (AsSmall.{max u v} (Module.FiniteFreePresentation R M))
  let _ : PartialOrder α := hpo; have _ : IsDirectedOrder α := ⟨hdir_rel.directed⟩
  let _ : Nonempty α := hne; let _ : F₀.Final := hfinal₀
  let F : α ⥤ Module.FiniteFreePresentation R M := F₀ ⋙ s.inverse
  have _ : F.Final := Functor.final_comp F₀ s.inverse
  let eM := Module.FiniteFreePresentation.directLimitLinearEquiv F
  let ed : homogeneousSubmodule (R := R)
      (M := Module.DirectLimit (fun a ↦ Fin (F.obj a).rank →₀ R)
        (Module.FiniteFreePresentation.pullbackTransition F)) d ≃ₗ[R]
      homogeneousSubmodule (R := R) (M := M) d :=
    LinearEquiv.ofLinearMap (mapHomogeneousSubmodule eM.toLinearMap d)
      (mapHomogeneousSubmodule eM.symm.toLinearMap d)
      (by rw [mapHomogeneousSubmodule_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, mapHomogeneousSubmodule_id])
      (by rw [mapHomogeneousSubmodule_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, mapHomogeneousSubmodule_id])
  exact Module.Flat.of_directLimit_linearEquiv
    (fun a b hab ↦ mapHomogeneousSubmodule
      (Module.FiniteFreePresentation.pullbackTransition F a b hab) d)
    ((homogeneousDirectLimitLinearEquiv (fun a ↦ Fin (F.obj a).rank →₀ R)
      (Module.FiniteFreePresentation.pullbackTransition F) d).trans ed)

/-- Over a commutative ring `R`, if `M` is flat over `R`, `DividedPowerAlgebra R M` is flat. -/
instance instFlat [Module.Flat R M] : Module.Flat R (DividedPowerAlgebra R M) := by
  have : Module.Flat R (⨁ d, homogeneousSubmodule (R := R) (M := M) d) := inferInstance
  exact Module.Flat.of_linearEquiv
    (DirectSum.decomposeLinearEquiv (homogeneousSubmodule (R := R) (M := M)))

/-- Over a commutative ring `R`, if `M` is flat over `R`, `DividedPowerAlgebra R M` is faithfully
flat. -/
instance instFaithfullyFlat [Module.Flat R M] :
    Module.FaithfullyFlat R (DividedPowerAlgebra R M) := by
  rw [Module.FaithfullyFlat.iff_flat_and_rTensor_faithful]
  refine ⟨inferInstance, fun N _ _ _ ↦ ?_⟩
  have : Nontrivial (N × (N ⊗[R] augmentationIdeal R M)) := inferInstance
  exact (((LinearEquiv.lTensor N (augmentationSplitting R M)).trans
    (TensorProduct.prodRight R R N R (augmentationIdeal R M))).trans
    ((TensorProduct.rid R N).prodCongr (LinearEquiv.refl R _))).toEquiv.nontrivial

variable (R M) in
/-- **Govorov–Lazard Flatness and Faithful Flatness of Divided Power Algebras.** Over a commutative
ring `R`, flatness of `M`, degreewise flatness of `homogeneousSubmodule d`, flatness of
`DividedPowerAlgebra R M`, and faithful flatness of `DividedPowerAlgebra R M` are equivalent. -/
theorem flat_tfae :
    List.TFAE [Module.Flat R M,
      ∀ d : ℕ, Module.Flat R (homogeneousSubmodule (R := R) (M := M) d),
      Module.Flat R (DividedPowerAlgebra R M),
      Module.FaithfullyFlat R (DividedPowerAlgebra R M)] := by
  tfae_have 1 → 4 := fun _ ↦ inferInstance
  tfae_have 4 → 3 := fun h ↦ h.toFlat
  tfae_have 3 → 2 := fun _ ↦
    Module.Flat.directSum_iff.mp <| Module.Flat.of_linearEquiv
      (DirectSum.decomposeLinearEquiv (homogeneousSubmodule (R := R) (M := M))).symm
  tfae_have 2 → 1 := fun h ↦ by
    have := h 1; exact Module.Flat.of_linearEquiv (homogeneousOneEquiv R M)
  tfae_finish

@[simp] theorem flat_iff : Module.Flat R (DividedPowerAlgebra R M) ↔ Module.Flat R M :=
  (flat_tfae R M).out 3 1

@[simp] theorem faithfullyFlat_iff :
    Module.FaithfullyFlat R (DividedPowerAlgebra R M) ↔ Module.Flat R M :=
  (flat_tfae R M).out 4 1

/-- Active witness: `DividedPowerAlgebra ℤ ℚ` is faithfully flat over `ℤ` yet not free over `ℤ`. -/
theorem faithfullyFlat_and_not_free_int_rat :
    Module.FaithfullyFlat ℤ (DividedPowerAlgebra ℤ ℚ) ∧
      ¬ Module.Free ℤ (DividedPowerAlgebra ℤ ℚ) := by
  refine ⟨by rw [faithfullyFlat_iff]; exact Module.flat_int_rat, fun hfree ↦ ?_⟩
  let b := Module.Free.chooseBasis ℤ (DividedPowerAlgebra ℤ ℚ)
  have hne : dp ℤ 1 (1 : ℚ) ≠ 0 := fun h0 ↦ by
    have hsub : homogeneousOneEquiv ℤ ℚ (1 : ℚ) = 0 := Subtype.ext (by simpa using h0)
    exact one_ne_zero ((homogeneousOneEquiv ℤ ℚ).injective (hsub.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr
    (fun h ↦ hne (b.repr.injective (h.trans (map_zero _).symm)))
  have hne_c : b.repr (dp ℤ 1 (1 : ℚ)) i ≠ 0 := Finsupp.mem_support_iff.mp hi
  let k : ℕ := (b.repr (dp ℤ 1 (1 : ℚ)) i).natAbs + 1
  have hpow : dp ℤ 1 (1 : ℚ) = (2 ^ k : ℤ) • dp ℤ 1 (((2 : ℚ) ^ k)⁻¹) := by
    conv_lhs => rw [show (1 : ℚ) = (2 ^ k : ℤ) • (((2 : ℚ) ^ k)⁻¹) by
      rw [zsmul_eq_mul]; push_cast; exact (mul_inv_cancel₀ (pow_ne_zero k (by norm_num))).symm]
    rw [dp_smul, pow_one]
  have hc := congrArg (fun v : _ →₀ ℤ ↦ v i) (congrArg b.repr hpow)
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hc
  have hdvd : 2 ^ k ∣ (b.repr (dp ℤ 1 (1 : ℚ)) i).natAbs :=
    Int.natCast_dvd.mp ⟨b.repr (dp ℤ 1 ((2 : ℚ) ^ k)⁻¹) i, by simpa using hc⟩
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hne_c) hdvd
  have : k < 2 ^ k := Nat.lt_two_pow_self; omega

/-- Non-tautology witness: `DividedPowerAlgebra ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})` is not flat. -/
theorem not_flat_int_quot_two :
    ¬ Module.Flat ℤ (DividedPowerAlgebra ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})) := by
  rw [flat_iff]; exact Module.not_flat_int_quot_two

end LazardFlatness

section SymmetricDuality
universe v w

/-- Symmetric `R`-multilinear map `(Fin d → Module.Dual R M) →ₘₗ[R] (homogeneousSubmodule d)*`
precomposing `TensorPower.multilinearMapToDual` with Roby's symmetrization `toTensorPower d`. -/
noncomputable def dualPairingMultilinear (R : Type) [CommSemiring R] (M : Type v) [AddCommMonoid M]
    [Module R M] (d : ℕ) :
    (Fin d → Module.Dual R M) →ₘₗ[R] Module.Dual R (homogeneousSubmodule (R := R) (M := M) d) :=
  (toTensorPower (R := R) (M := M) d).dualMap.compMultilinearMap
    (TensorPower.multilinearMapToDual R M d)

/-- `dualPairingMultilinear` is invariant under permuting the `Fin d` linear-functional factors. -/
@[simp] theorem dualPairingMultilinear_domDomCongr {R : Type} [CommSemiring R] {M : Type v}
    [AddCommMonoid M] [Module R M] (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    (dualPairingMultilinear R M d).domDomCongr σ = dualPairingMultilinear R M d := by
  refine MultilinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
  have hsymm := TensorPower.mem_symmetricTensors.mp (toTensorPower_mem_symmetricTensors d x) σ.symm
  change TensorPower.multilinearMapToDual R M d (fun i ↦ φ (σ i)) (toTensorPower d x) =
    TensorPower.multilinearMapToDual R M d φ (toTensorPower d x)
  have hlin :
      (TensorPower.multilinearMapToDual R M d (fun i ↦ φ (σ i))).comp
          (PiTensorProduct.reindex R (fun _ : Fin d ↦ M) σ.symm).toLinearMap =
        TensorPower.multilinearMapToDual R M d φ :=
    PiTensorProduct.ext <| MultilinearMap.ext fun v ↦ by
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, PiTensorProduct.reindex_tprod, Equiv.symm_symm,
        TensorPower.multilinearMapToDual_apply_tprod]
      exact Equiv.prod_comp σ fun i ↦ φ i (v i)
  exact (congrArg _ hsymm.symm).trans (LinearMap.congr_fun hlin (toTensorPower d x))

section PairingDefs
variable (R : Type) [CommSemiring R] (M : Type v) [AddCommMonoid M] [Module R M]

/-- Characteristic-free `R`-bilinear pairing `Sym^d_R(M*) →ₗ[R] homogeneousSubmodule d →ₗ[R] R`. -/
noncomputable def dualPairing (d : ℕ) :
    SymmetricPower R (Fin d) (Module.Dual R M) →ₗ[R]
      homogeneousSubmodule (R := R) (M := M) d →ₗ[R] R :=
  SymmetricPower.lift (dualPairingMultilinear R M d) (dualPairingMultilinear_domDomCongr d)

/-- Canonical `R`-linear comparison map `Γ^d_R(M*) →ₗ[R] (Sym^d_R(M))*`. -/
noncomputable def toSymmetricPowerDual (d : ℕ) :
    homogeneousSubmodule (R := R) (M := Module.Dual R M) d →ₗ[R]
      Module.Dual R (SymmetricPower R (Fin d) M) :=
  (SymmetricPower.map (ι := Fin d) (Module.Dual.eval R M)).dualMap.comp
    (dualPairing R (Module.Dual R M) d).flip

end PairingDefs

section PairingAPI
variable {R : Type} [CommSemiring R] {M : Type v} [AddCommMonoid M] [Module R M]

theorem dualPairingMultilinear_def (d : ℕ) :
    dualPairingMultilinear R M d = (toTensorPower (R := R) (M := M) d).dualMap.compMultilinearMap
      (TensorPower.multilinearMapToDual R M d) := by rfl

theorem dualPairing_def (d : ℕ) :
    dualPairing R M d = SymmetricPower.lift (dualPairingMultilinear R M d)
      (dualPairingMultilinear_domDomCongr d) := by rfl

@[simp, grind =] theorem dualPairing_tprod_apply (d : ℕ) (φ : Fin d → Module.Dual R M)
    (x : homogeneousSubmodule (R := R) (M := M) d) :
    dualPairing R M d (⨂ₛ[R] i, φ i) x =
      TensorPower.pairingDual R M d (⨂ₜ[R] i, φ i) (toTensorPower d x) := by
  rw [dualPairing, SymmetricPower.lift_tprod]
  change TensorPower.multilinearMapToDual R M d φ (toTensorPower d x) = _
  rw [TensorPower.pairingDual, PiTensorProduct.lift.tprod]

/-- Evaluation of `DividedPowerAlgebra.dualPairing` on a symmetric tensor of functionals and a
divided-power generator `dp R d m`. -/
@[grind =] theorem dualPairing_tprod_dp (d : ℕ) (φ : Fin d → Module.Dual R M) (m : M) :
    dualPairing R M d (⨂ₛ[R] i, φ i) ⟨dp R d m, dp_mem_homogeneousSubmodule d m⟩ = ∏ i, φ i m := by
  rw [dualPairing_tprod_apply, toTensorPower_dp, TensorPower.pairingDual_tprod_tprod]

/-- Naturality of `dualPairing` with respect to an `R`-linear map `f : M →ₗ[R] N`. -/
theorem dualPairing_map_dualMap {N : Type w} [AddCommMonoid N] [Module R N] (d : ℕ)
    (f : M →ₗ[R] N) (w : SymmetricPower R (Fin d) (Module.Dual R N))
    (x : homogeneousSubmodule (R := R) (M := M) d) :
    dualPairing R M d (SymmetricPower.map f.dualMap w) x =
      dualPairing R N d w (mapHomogeneousSubmodule f d x) := by
  have hlin :
      (dualPairing R M d).comp (SymmetricPower.map (ι := Fin d) f.dualMap) =
        (mapHomogeneousSubmodule f d).dualMap.comp (dualPairing R N d) := by
    refine SymmetricPower.ext fun ψ ↦ LinearMap.ext fun y ↦ ?_
    simp only [LinearMap.comp_apply, SymmetricPower.map_tprod, dualPairing_tprod_apply,
      LinearMap.dualMap_apply]
    have hnat := DFunLike.congr_fun (toTensorPower_comp_mapHomogeneousSubmodule d f) y
    simp only [LinearMap.comp_apply] at hnat; rw [hnat]
    have htp :
        (TensorPower.pairingDual R N d (⨂ₜ[R] i, ψ i)).comp
            (PiTensorProduct.map fun _ : Fin d ↦ f) =
          TensorPower.pairingDual R M d (⨂ₜ[R] i, f.dualMap (ψ i)) :=
      PiTensorProduct.ext (MultilinearMap.ext fun _ ↦ by simp [PiTensorProduct.map_tprod])
    exact (DFunLike.congr_fun htp (toTensorPower d y)).symm
  exact LinearMap.congr_fun₂ hlin w x

theorem toSymmetricPowerDual_def (d : ℕ) :
    toSymmetricPowerDual R M d = (SymmetricPower.map (ι := Fin d)
      (Module.Dual.eval R M)).dualMap.comp (dualPairing R (Module.Dual R M) d).flip := by rfl

@[simp, grind =] theorem toSymmetricPowerDual_apply (d : ℕ)
    (x : homogeneousSubmodule (R := R) (M := Module.Dual R M) d) (w : SymmetricPower R (Fin d) M) :
    toSymmetricPowerDual R M d x w =
      dualPairing R (Module.Dual R M) d (SymmetricPower.map (Module.Dual.eval R M) w) x := by rfl

/-- Evaluation of `DividedPowerAlgebra.toSymmetricPowerDual` on a divided-power generator
`dp R d φ` and a pure symmetric tensor `⨂ₛ[R] i, v i`. -/
@[grind =] theorem toSymmetricPowerDual_dp_tprod (d : ℕ) (φ : Module.Dual R M)
    (v : Fin d → M) :
    toSymmetricPowerDual R M d ⟨dp R d φ, dp_mem_homogeneousSubmodule d φ⟩ (⨂ₛ[R] i, v i) =
      ∏ i, φ (v i) := by
  rw [toSymmetricPowerDual_apply, SymmetricPower.map_tprod, dualPairing_tprod_dp]; rfl

/-- Naturality of `toSymmetricPowerDual` with respect to an `R`-linear map `f : M →ₗ[R] N`. -/
theorem toSymmetricPowerDual_map_dualMap {N : Type w} [AddCommMonoid N] [Module R N] (d : ℕ)
    (f : M →ₗ[R] N) (y : homogeneousSubmodule (R := R) (M := Module.Dual R N) d)
    (w : SymmetricPower R (Fin d) M) :
    toSymmetricPowerDual R M d (mapHomogeneousSubmodule f.dualMap d y) w =
      toSymmetricPowerDual R N d y (SymmetricPower.map f w) := by
  rw [toSymmetricPowerDual_apply, ← dualPairing_map_dualMap, toSymmetricPowerDual_apply]
  have heval : f.dualMap.dualMap.comp (Module.Dual.eval R M) = (Module.Dual.eval R N).comp f :=
    LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  have hmap : SymmetricPower.map (ι := Fin d) f.dualMap.dualMap
      (SymmetricPower.map (Module.Dual.eval R M) w) =
      SymmetricPower.map (Module.Dual.eval R N) (SymmetricPower.map f w) := by
    change ((SymmetricPower.map (ι := Fin d) f.dualMap.dualMap).comp
        (SymmetricPower.map (ι := Fin d) (Module.Dual.eval R M))) w =
      ((SymmetricPower.map (ι := Fin d) (Module.Dual.eval R N)).comp
        (SymmetricPower.map (ι := Fin d) f)) w
    rw [← SymmetricPower.map_comp, heval, SymmetricPower.map_comp]
  rw [hmap]

/-- Kronecker basis duality between `b.dualBasis.symmetricPower d` and `homogeneousBasis b d`. -/
theorem dualPairing_dualBasis_homogeneousBasis {ι : Type w} [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι R M) (d : ℕ) (s t : Sym ι d) :
    dualPairing R M d (b.dualBasis.symmetricPower d s)
        (homogeneousBasis b d (Sym.equivFinsuppDegree ι d t)) =
      if s = t then 1 else 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨u, rfl⟩ := Sym.ofFn_surjective s
  rw [Module.Basis.symmetricPower_apply, Module.Basis.coe_dualBasis,
    SymmetricPower.tprodOfSym_ofFn, dualPairing_tprod_apply]
  let k := Sym.equivFinsuppDegree ι d t
  have hhb : homogeneousBasis b d k =
      ⟨dpMonomial b k.val, dpMonomial_mem_homogeneousSubmodule_of_degree_eq b k.val k.property⟩ :=
    Subtype.ext (coe_homogeneousBasis_apply b d k)
  rw [hhb, toTensorPower_dpMonomial_eq_sum, map_sum]
  have hk_coe : (k : ι →₀ ℕ) = Multiset.toFinsupp (t : Multiset ι) :=
    Sym.coe_equivFinsuppDegree_apply d t
  have hw_iff : ∀ w : Fin d → ι,
      w ∈ (Fintype.piFinset fun _ : Fin d ↦ k.val.support).filter
          (fun w ↦ (∑ r, Finsupp.single (w r) 1 : ι →₀ ℕ) = k.val) ↔
        Sym.ofFn w = t := fun w ↦ by
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun ⟨_, hw⟩ ↦ (count_sym_eq_finsupp_iff t k rfl w).mpr hw,
      fun hwt ↦ ⟨fun r ↦ ?_, (count_sym_eq_finsupp_iff t k rfl w).mp hwt⟩⟩
    rw [Finsupp.mem_support_iff, hk_coe, Multiset.toFinsupp_apply, ← hwt, Sym.count_coe_ofFn,
      Finset.card_ne_zero]
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩⟩
  have heval : ∀ w : Fin d → ι,
      TensorPower.pairingDual R M d (⨂ₜ[R] i, b.coord (u i)) (⨂ₜ[R] i, b (w i)) =
        if w = u then (1 : R) else 0 := fun w ↦ by
    rw [TensorPower.pairingDual_tprod_tprod]
    by_cases hwu : w = u
    · rw [ite_eq_left hwu]; subst hwu
      exact Finset.prod_eq_one fun i _ ↦ by simp [Module.Basis.coord_apply]
    · rw [ite_eq_right hwu]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hwu
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        ite_eq_right hi.symm]
  simp_rw [heval]; rw [Finset.sum_ite_eq']
  by_cases hut : Sym.ofFn u = t
  · rw [ite_eq_left hut, ite_eq_left ((hw_iff u).mpr hut)]
  · rw [ite_eq_right hut, ite_eq_right (mt (hw_iff u).mp hut)]

private lemma kronecker_symm_eq {α : Type*} [DecidableEq α] (s t : α) :
    (if s = t then (1 : R) else 0) = if t = s then 1 else 0 := by
  by_cases h : s = t; · subst h; rfl
  rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

private lemma bijective_of_kronecker {α : Type*} [Finite α] [DecidableEq α]
    {P Q : Type*} [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
    (B₁ : Module.Basis α R P) (B₂ : Module.Basis α R Q) (L : P →ₗ[R] Module.Dual R Q)
    (hpair : ∀ s t : α, L (B₁ s) (B₂ t) = if s = t then 1 else 0) :
    Function.Bijective L := by
  let _ : Fintype α := Fintype.ofFinite α
  have hB₁ : ∀ s : α, L (B₁ s) = B₂.dualBasis s := fun s ↦ B₂.ext fun t ↦ by
    rw [hpair, Module.Basis.dualBasis_apply_self, kronecker_symm_eq]
  let inv : Module.Dual R Q →ₗ[R] P := B₂.dualBasis.constr R B₁
  exact ⟨LinearMap.injective_of_comp_eq_id L inv (B₁.ext fun s ↦ by
      rw [LinearMap.comp_apply, hB₁]; dsimp only [inv]
      rw [Module.Basis.constr_basis, LinearMap.id_apply]),
    LinearMap.surjective_of_comp_eq_id inv L (B₂.dualBasis.ext fun s ↦ by
      rw [LinearMap.comp_apply]; dsimp only [inv]
      rw [Module.Basis.constr_basis, hB₁, LinearMap.id_apply])⟩

private theorem dualPairing_bijective_of_basis {ι : Type w} [Finite ι] (b : Module.Basis ι R M)
    (d : ℕ) : Function.Bijective (dualPairing R M d) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  refine bijective_of_kronecker (b.dualBasis.symmetricPower d)
    ((homogeneousBasis b d).reindex (Sym.equivFinsuppDegree ι d).symm) (dualPairing R M d)
    fun s t ↦ ?_
  rw [Module.Basis.reindex_apply, Equiv.symm_symm]
  exact dualPairing_dualBasis_homogeneousBasis b d s t

private theorem toSymmetricPowerDual_bijective_of_basis {ι : Type w} [Finite ι]
    (b : Module.Basis ι R M) (d : ℕ) : Function.Bijective (toSymmetricPowerDual R M d) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hbidual : ∀ i : ι, (Module.Dual.eval R M) (b i) = b.dualBasis.dualBasis i := fun i ↦
    b.dualBasis.ext fun j ↦ by
      rw [Module.Dual.eval_apply, Module.Basis.dualBasis_apply_self,
        Module.Basis.dualBasis_apply_self, kronecker_symm_eq]
  refine bijective_of_kronecker
    ((homogeneousBasis b.dualBasis d).reindex (Sym.equivFinsuppDegree ι d).symm)
    (b.symmetricPower d) (toSymmetricPowerDual R M d) fun s t ↦ ?_
  obtain ⟨u, rfl⟩ := Sym.ofFn_surjective t
  rw [toSymmetricPowerDual_apply, Module.Basis.symmetricPower_apply,
    SymmetricPower.tprodOfSym_ofFn, SymmetricPower.map_tprod]
  simp_rw [hbidual]
  rw [← SymmetricPower.tprodOfSym_ofFn, ← Module.Basis.symmetricPower_apply,
    Module.Basis.reindex_apply, Equiv.symm_symm,
    dualPairing_dualBasis_homogeneousBasis b.dualBasis d (Sym.ofFn u) s, kronecker_symm_eq]

private lemma bijective_of_retract {A B C D : Type*}
    (α : A → B) (β : C → D) (i₁ : A → C) (r₁ : C → A) (i₂ : B → D) (r₂ : D → B)
    (hr₁ : ∀ a, r₁ (i₁ a) = a) (hr₂ : ∀ b, r₂ (i₂ b) = b)
    (hcomm₁ : ∀ a, β (i₁ a) = i₂ (α a)) (hcomm₂ : ∀ c, α (r₁ c) = r₂ (β c))
    (hβ : Function.Bijective β) : Function.Bijective α :=
  ⟨fun a₁ a₂ ha ↦ by
    have h2 : i₁ a₁ = i₁ a₂ := hβ.1 (by rw [hcomm₁, hcomm₁, ha])
    rw [← hr₁ a₁, h2, hr₁ a₂],
   fun b ↦ let ⟨c, hc⟩ := hβ.2 (i₂ b); ⟨r₁ c, by rw [hcomm₂, hc, hr₂]⟩⟩

/-- Whenever `M` is finitely generated projective over `R`, `dualPairing R M d` is bijective. -/
theorem dualPairing_bijective [Module.Projective R M] [Module.Finite R M] (d : ℕ) :
    Function.Bijective (dualPairing R M d) := by
  obtain ⟨n, p, s, _, _, hps⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  have hsp : s.dualMap.comp p.dualMap = LinearMap.id :=
    LinearMap.ext fun φ ↦ LinearMap.ext fun m ↦ congrArg φ (DFunLike.congr_fun hps m)
  refine bijective_of_retract (⇑(dualPairing R M d)) (⇑(dualPairing R (Fin n → R) d))
    (⇑(SymmetricPower.map (ι := Fin d) p.dualMap)) (⇑(SymmetricPower.map (ι := Fin d) s.dualMap))
    (⇑(mapHomogeneousSubmodule p d).dualMap) (⇑(mapHomogeneousSubmodule s d).dualMap)
    (fun a ↦ by
      change ((SymmetricPower.map (ι := Fin d) s.dualMap).comp
        (SymmetricPower.map (ι := Fin d) p.dualMap)) a = a
      rw [← SymmetricPower.map_comp, hsp, SymmetricPower.map_id, LinearMap.id_apply])
    (fun b ↦ LinearMap.ext fun x ↦ congrArg b <| by
      rw [← LinearMap.comp_apply, mapHomogeneousSubmodule_comp, hps, mapHomogeneousSubmodule_id,
        LinearMap.id_apply])
    (fun a ↦ LinearMap.ext fun y ↦ dualPairing_map_dualMap d p a y)
    (fun c ↦ LinearMap.ext fun x ↦ dualPairing_map_dualMap d s c x)
    (dualPairing_bijective_of_basis (Pi.basisFun R (Fin n)) d)

/-- For finitely generated projective `M`, `toSymmetricPowerDual R M d` is bijective. -/
theorem toSymmetricPowerDual_bijective [Module.Projective R M] [Module.Finite R M] (d : ℕ) :
    Function.Bijective (toSymmetricPowerDual R M d) := by
  obtain ⟨n, p, s, _, _, hps⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  have hsp : s.dualMap.comp p.dualMap = LinearMap.id :=
    LinearMap.ext fun φ ↦ LinearMap.ext fun m ↦ congrArg φ (DFunLike.congr_fun hps m)
  refine bijective_of_retract (⇑(toSymmetricPowerDual R M d))
    (⇑(toSymmetricPowerDual R (Fin n → R) d))
    (⇑(mapHomogeneousSubmodule p.dualMap d)) (⇑(mapHomogeneousSubmodule s.dualMap d))
    (⇑(SymmetricPower.map (ι := Fin d) p).dualMap) (⇑(SymmetricPower.map (ι := Fin d) s).dualMap)
    (fun a ↦ by
      rw [← LinearMap.comp_apply, mapHomogeneousSubmodule_comp, hsp, mapHomogeneousSubmodule_id,
        LinearMap.id_apply])
    (fun b ↦ LinearMap.ext fun w ↦ congrArg b <| by
      change ((SymmetricPower.map (ι := Fin d) p).comp
        (SymmetricPower.map (ι := Fin d) s)) w = w
      rw [← SymmetricPower.map_comp, hps, SymmetricPower.map_id, LinearMap.id_apply])
    (fun a ↦ LinearMap.ext fun y ↦ toSymmetricPowerDual_map_dualMap d p a y)
    (fun c ↦ LinearMap.ext fun x ↦ toSymmetricPowerDual_map_dualMap d s c x)
    (toSymmetricPowerDual_bijective_of_basis (Pi.basisFun R (Fin n)) d)

/-- **Canonical Duality `Sym^d_R(M*) ≃ₗ[R] (Γ^d_R(M))*`** for finitely generated projective `M`. -/
noncomputable def symmetricPowerDualEquiv [Module.Projective R M] [Module.Finite R M] (d : ℕ) :
    SymmetricPower R (Fin d) (Module.Dual R M) ≃ₗ[R]
      Module.Dual R (homogeneousSubmodule (R := R) (M := M) d) :=
  LinearEquiv.ofBijective (dualPairing R M d) (dualPairing_bijective d)

@[simp, grind =] theorem symmetricPowerDualEquiv_apply [Module.Projective R M] [Module.Finite R M]
    (d : ℕ) (w : SymmetricPower R (Fin d) (Module.Dual R M)) :
    symmetricPowerDualEquiv d w = dualPairing R M d w := by rfl

@[simp, grind =] theorem symmetricPowerDualEquiv_toLinearMap [Module.Projective R M]
    [Module.Finite R M] (d : ℕ) :
    (symmetricPowerDualEquiv (R := R) (M := M) d).toLinearMap = dualPairing R M d := by rfl

/-- **Canonical Duality `Γ^d_R(M*) ≃ₗ[R] (Sym^d_R(M))*`** for finitely generated projective `M`. -/
noncomputable def dualEquivSymmetricPower [Module.Projective R M] [Module.Finite R M] (d : ℕ) :
    homogeneousSubmodule (R := R) (M := Module.Dual R M) d ≃ₗ[R]
      Module.Dual R (SymmetricPower R (Fin d) M) :=
  LinearEquiv.ofBijective (toSymmetricPowerDual R M d) (toSymmetricPowerDual_bijective d)

@[simp, grind =] theorem dualEquivSymmetricPower_apply [Module.Projective R M] [Module.Finite R M]
    (d : ℕ) (x : homogeneousSubmodule (R := R) (M := Module.Dual R M) d) :
    dualEquivSymmetricPower d x = toSymmetricPowerDual R M d x := by rfl

@[simp, grind =] theorem dualEquivSymmetricPower_toLinearMap [Module.Projective R M]
    [Module.Finite R M] (d : ℕ) :
    (dualEquivSymmetricPower (R := R) (M := M) d).toLinearMap = toSymmetricPowerDual R M d := by rfl

end PairingAPI

end SymmetricDuality

end DividedPowerAlgebra
