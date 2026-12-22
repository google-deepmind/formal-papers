module

public import PaperLib.GroupTheory.Finite.Hall.Basic
public import PaperLib.GroupTheory.Finite.Hall.PiGroup
public import PaperLib.GroupTheory.Finite.Hall.Solvable
public import PaperLib.RepresentationTheory.BrauerBlock.HenselianLift
public import PaperLib.RepresentationTheory.BrauerBlock.SchurGroupAlgebra
public import PaperLib.RepresentationTheory.GrothendieckGroup.ModularDecomposition.Lattice
public import PaperLib.RepresentationTheory.GrothendieckGroup.ModularDecomposition.Map
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.Basic

import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.Algebra.Module.Projective.LinearMap
import TauCeti.Algebra.Module.ProjectiveCover.Existence
import TauCeti.Algebra.Module.ProjectiveCover.Multiplicity
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RingTheory.Idempotents.Primitive.Decomposition
import TauCeti.RingTheory.Semisimple.Schur

/-!
# Split Block Expansions, Block Orthogonality, Cartan Indecomposability, and Ordinary Block Kernels

For a finite group $G$ and a Henselian modular triple $(K, R, F)$ of residue characteristic $p$,
this module proves: (1) the split central expansion $e = \sum_{\rho_r \in \mathrm{Irr}(e)}
e_{\rho_r}$ over Schur-split $K[G]$ and non-emptiness $\mathrm{Irr}(B) \ne \emptyset$ for lifted
block idempotents; (2) block orthogonality of homomorphisms, Jordan--Hölder multiplicities, Cartan
matrices, and Brauer decomposition matrices across distinct blocks $b \ne b'$, together with
indecomposability of the block Cartan submatrix $C_B$ and the diagonal consequence $l(B) = 1$;
(3) the Michler--Navarro characterization of `MonoidAlgebra.ordinaryBlockKernel`
$\mathrm{Ker}(B) \trianglelefteq G$ as the $\hat{b}$-stabilizer, as $\bigcap_{\chi \in
\mathrm{Irr}(B)} \ker(\chi)$, and as $O_{p'}(\ker(\rho_0))$ for every $\rho_0 \in \mathrm{Irr}(B)$,
specializing to $\mathrm{Ker}(B_0) = O_{p'}(G)$; and (4) `Multiplicative (ZMod 2)` witnesses over
$\mathbb{Z}_2$ and $\mathbb{Z}_3$.

## Main declarations

* `MonoidAlgebra.eq_sum_primitiveCentralIdempotent_filter_belongsToBlock`,
  `MonoidAlgebra.mapRingHom_centralLift_eq_sum_primitiveCentralIdempotent`,
  `MonoidAlgebra.exists_belongsToBlock_mapRingHom_centralLift`.
* `MonoidAlgebra.subsingleton_linearMap_of_belongsToBlock`,
  `MonoidAlgebra.belongsToBlock_of_isProjectiveCover_iff`,
  `TauCeti.cartanMatrix_eq_zero_of_belongsToBlock`,
  `TauCeti.decompositionMatrix_eq_zero_of_belongsToBlock`,
  `TauCeti.not_exists_partition_cartanMatrix_eq_zero_of_isBlockIdempotent`,
  `TauCeti.uniqueBelongsToBlockOfCartanMatrixDiagonal`,
  `TauCeti.card_belongsToBlock_eq_one_of_cartanMatrix_diagonal`.
* `MonoidAlgebra.leftMulStabilizer`, `MonoidAlgebra.ordinaryBlockKernel`,
  `MonoidAlgebra.instNormalOrdinaryBlockKernel`, `MonoidAlgebra.ordinaryBlockKernel_eq_iInf_ker`,
  `MonoidAlgebra.single_mul_eq_of_mem_ordinaryBlockKernel`,
  `MonoidAlgebra.isPiGroup_ordinaryBlockKernel`, `MonoidAlgebra.coprime_card_ordinaryBlockKernel`,
  `MonoidAlgebra.ordinaryBlockKernel_le_piCore`,
  `MonoidAlgebra.ordinaryBlockKernel_eq_map_piCore_ker`,
  `MonoidAlgebra.ordinaryBlockKernel_principalBlockIdempotent`.
* `MonoidAlgebra.ordinaryBlockKernel_principal_padicInt_two_zmod_two_eq_bot`,
  `MonoidAlgebra.ordinaryBlockKernel_principal_padicInt_three_zmod_two_eq_top`,
  `MonoidAlgebra.ordinaryBlockKernel_nonprincipal_padicInt_three_zmod_two_eq_bot`.
-/

public section

open CategoryTheory CategoryTheory.ObjectProperty
open scoped MonoidAlgebra Pointwise TensorProduct

universe u v w

/-! ### 1. Split Central Expansion of Central and Lifted Block Idempotents -/

namespace MonoidAlgebra

private theorem mapRingHom_mem_centralIdempotents_of {R S M : Type*} [Ring R] [CommRing S]
    [Monoid M] (f : R →+* S) {e : R[M]} (he : e ∈ TauCeti.centralIdempotents R[M]) :
    mapRingHom M f e ∈ TauCeti.centralIdempotents S[M] := by
  refine TauCeti.mem_centralIdempotents.mpr
    ⟨(TauCeti.isIdempotentElem_of_mem_centralIdempotents he).map (mapRingHom M f),
      Subring.mem_center_iff.mpr fun y ↦ ?_⟩
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => rw [add_mul, mul_add, hu, hv]
  | single m s =>
    have hcomm : single m (1 : S) * mapRingHom M f e = mapRingHom M f e * single m (1 : S) := by
      rw [← map_one f, ← mapRingHom_single, ← map_mul, ← map_mul,
        TauCeti.mul_comm_of_mem_centralIdempotents he]
    have hsingle : single m s = single m (1 : S) * algebraMap S S[M] s := by simp
    rw [hsingle, mul_assoc, Algebra.commute_algebraMap_left, ← mul_assoc, hcomm, mul_assoc]

private theorem mapRingHom_injective_of {R S M : Type*} [Semiring R] [Semiring S] [Monoid M]
    {f : R →+* S} (hf : Function.Injective f) : Function.Injective (mapRingHom M f) :=
  fun x y hxy ↦ by
    ext m; exact hf (by simpa only [coeff_mapRingHom] using congrArg (fun z ↦ z.coeff m) hxy)

section SplitExpansion

variable {K : Type u} {G : Type v} {V : Type w} [Field K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V]

omit [Fintype G] in
private theorem nontrivial_of_isIrreducible (σ : Representation K G V) [hσ : σ.IsIrreducible] :
    Nontrivial V := by
  have : IsSimpleModule K[G] σ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule σ).mp hσ
  have : Nontrivial σ.asModule := IsSimpleModule.nontrivial K[G] σ.asModule
  exact σ.asModuleEquiv.symm.toEquiv.nontrivial

/-- Over Schur-split `K[G]` (`IsUnit (Nat.card G : K)`), an irreducible `σ` belongs to
`e ∈ TauCeti.centralIdempotents K[G]` iff `e * primitiveCentralIdempotent σ = e_σ`. -/
theorem belongsToBlock_iff_mul_primitiveCentralIdempotent_eq (hG : IsUnit (Nat.card G : K))
    [Algebra.IsSchurSplit K K[G]] (σ : Representation K G V) [σ.IsIrreducible] {e : K[G]}
    (he : e ∈ TauCeti.centralIdempotents K[G]) :
    BelongsToBlock e σ.asModule ↔
      e * TauCeti.Representation.primitiveCentralIdempotent σ =
        TauCeti.Representation.primitiveCentralIdempotent σ := by
  classical
  have : Nontrivial V := nontrivial_of_isIrreducible σ
  have hb :=
    TauCeti.Representation.isBlockIdempotent_primitiveCentralIdempotent_of_isSchurSplit hG σ
  have hact : σ.asAlgebraHom (TauCeti.Representation.primitiveCentralIdempotent σ) = 1 := by
    rw [TauCeti.Representation.asAlgebraHom_primitiveCentralIdempotent_of_isSchurSplit hG σ σ]
    exact ite_eq_left ⟨Representation.Equiv.refl σ⟩
  rw [belongsToBlock_asModule_iff]
  refine ⟨fun h1 ↦ (hb.mul_eq_zero_or_eq he).resolve_left fun h0 ↦ one_ne_zero (α := Module.End K V)
    <| by simpa only [map_mul, h1, hact, mul_one, map_zero] using congrArg σ.asAlgebraHom h0,
    fun hmul ↦ ?_⟩
  have h := congrArg σ.asAlgebraHom hmul; rwa [map_mul, hact, mul_one] at h

/-- Over Schur-split `K[G]` (`IsUnit (Nat.card G : K)`), an irreducible `σ` fails to belong to
`e ∈ TauCeti.centralIdempotents K[G]` iff `e * primitiveCentralIdempotent σ = 0`. -/
theorem not_belongsToBlock_iff_mul_primitiveCentralIdempotent_eq_zero
    (hG : IsUnit (Nat.card G : K)) [Algebra.IsSchurSplit K K[G]] (σ : Representation K G V)
    [σ.IsIrreducible] {e : K[G]} (he : e ∈ TauCeti.centralIdempotents K[G]) :
    ¬ BelongsToBlock e σ.asModule ↔
      e * TauCeti.Representation.primitiveCentralIdempotent σ = 0 := by
  have hb :=
    TauCeti.Representation.isBlockIdempotent_primitiveCentralIdempotent_of_isSchurSplit hG σ
  rw [belongsToBlock_iff_mul_primitiveCentralIdempotent_eq hG σ he]
  exact ⟨fun hne ↦ (hb.mul_eq_zero_or_eq he).resolve_right hne,
    fun h0 heq ↦ hb.ne_zero (heq.symm.trans h0)⟩

variable {J : Type*} [Fintype J] {U : J → Type w} [∀ r, AddCommGroup (U r)] [∀ r, Module K (U r)]
  (ρ : ∀ r, Representation K G (U r)) [∀ r, (ρ r).IsIrreducible] [Algebra.IsSchurSplit K K[G]]

/-- **Split Expansion of Central Idempotents**: over Schur-split `K[G]` (`IsUnit (Nat.card G : K)`),
every central idempotent `e` equals
`∑ r ∈ filter (BelongsToBlock e), primitiveCentralIdempotent (ρ r)`. -/
theorem eq_sum_primitiveCentralIdempotent_filter_belongsToBlock (hG : IsUnit (Nat.card G : K))
    (hind : Pairwise fun r s ↦ IsEmpty ((ρ r).Equiv (ρ s)))
    (hexh : ∀ {W : Type u} [AddCommGroup W] [Module K W] (σ : Representation K G W),
      σ.IsIrreducible → ∃ r, Nonempty (σ.Equiv (ρ r)))
    {e : K[G]} (he : e ∈ TauCeti.centralIdempotents K[G])
    [DecidablePred fun r : J ↦ BelongsToBlock e (ρ r).asModule] :
    e = ∑ r ∈ Finset.univ.filter (fun r ↦ BelongsToBlock e (ρ r).asModule),
      TauCeti.Representation.primitiveCentralIdempotent (ρ r) := by
  have h1 :=
    (TauCeti.Representation.completeOrthogonalIdempotents_primitiveCentralIdempotent_of_isSchurSplit
      ρ hG hind hexh).complete
  calc e = e * ∑ r, TauCeti.Representation.primitiveCentralIdempotent (ρ r) := by rw [h1, mul_one]
    _ = ∑ r, e * TauCeti.Representation.primitiveCentralIdempotent (ρ r) := Finset.mul_sum _ _ _
    _ = ∑ r, if BelongsToBlock e (ρ r).asModule then
          TauCeti.Representation.primitiveCentralIdempotent (ρ r) else 0 :=
        Finset.sum_congr rfl fun r _ ↦ by
          by_cases hr : BelongsToBlock e (ρ r).asModule
          · rw [ite_eq_left hr,
              (belongsToBlock_iff_mul_primitiveCentralIdempotent_eq hG (ρ r) he).mp hr]
          · rw [ite_eq_right hr,
              (not_belongsToBlock_iff_mul_primitiveCentralIdempotent_eq_zero hG (ρ r) he).mp hr]
    _ = ∑ r ∈ Finset.univ.filter (fun r ↦ BelongsToBlock e (ρ r).asModule),
          TauCeti.Representation.primitiveCentralIdempotent (ρ r) := by rw [Finset.sum_filter]

end SplitExpansion

section HenselianSplitExpansion

variable {R F : Type*} {K : Type u} {G : Type v} [CommRing R] [CommRing F] [Algebra R F]
  [Field K] [Algebra R K] [Group G] [Fintype G] {I : Ideal R} [HenselianRing R I]
  (hπ : Function.Surjective (algebraMap R F)) (hI : RingHom.ker (algebraMap R F) = I)
  {J : Type*} [Fintype J] {U : J → Type w} [∀ r, AddCommGroup (U r)] [∀ r, Module K (U r)]
  (ρ : ∀ r, Representation K G (U r)) [∀ r, (ρ r).IsIrreducible] [Algebra.IsSchurSplit K K[G]]

/-- **Split Expansion of Henselian Lifted Central Idempotents**: in Schur-split `K[G]` with
`IsUnit (Nat.card G : K)`, the embedded Henselian lift of `b ∈ centralIdempotents F[G]` equals the
sum of `primitiveCentralIdempotent (ρ r)` over ordinary irreducibles belonging to the lifted
block. -/
theorem mapRingHom_centralLift_eq_sum_primitiveCentralIdempotent
    {b : F[G]} (hb : b ∈ TauCeti.centralIdempotents F[G]) (hG : IsUnit (Nat.card G : K))
    (hind : Pairwise fun r s ↦ IsEmpty ((ρ r).Equiv (ρ s)))
    (hexh : ∀ {W : Type u} [AddCommGroup W] [Module K W] (σ : Representation K G W),
      σ.IsIrreducible → ∃ r, Nonempty (σ.Equiv (ρ r)))
    [DecidablePred fun r : J ↦
      BelongsToBlock (mapRingHom G (algebraMap R K) (centralLift hπ hI hb)) (ρ r).asModule] :
    mapRingHom G (algebraMap R K) (centralLift hπ hI hb) =
      ∑ r ∈ Finset.univ.filter (fun r ↦
          BelongsToBlock (mapRingHom G (algebraMap R K) (centralLift hπ hI hb)) (ρ r).asModule),
        TauCeti.Representation.primitiveCentralIdempotent (ρ r) :=
  eq_sum_primitiveCentralIdempotent_filter_belongsToBlock ρ hG hind hexh
    (mapRingHom_mem_centralIdempotents_of (algebraMap R K)
      (centralLift_mem_centralIdempotents hπ hI hb))

/-- Characteristic-zero specialization of
`mapRingHom_centralLift_eq_sum_primitiveCentralIdempotent`. -/
theorem mapRingHom_centralLift_eq_sum_primitiveCentralIdempotent_of_charZero
    {b : F[G]} (hb : b ∈ TauCeti.centralIdempotents F[G]) [CharZero K]
    (hind : Pairwise fun r s ↦ IsEmpty ((ρ r).Equiv (ρ s)))
    (hexh : ∀ {W : Type u} [AddCommGroup W] [Module K W] (σ : Representation K G W),
      σ.IsIrreducible → ∃ r, Nonempty (σ.Equiv (ρ r)))
    [DecidablePred fun r : J ↦
      BelongsToBlock (mapRingHom G (algebraMap R K) (centralLift hπ hI hb)) (ρ r).asModule] :
    mapRingHom G (algebraMap R K) (centralLift hπ hI hb) =
      ∑ r ∈ Finset.univ.filter (fun r ↦
          BelongsToBlock (mapRingHom G (algebraMap R K) (centralLift hπ hI hb)) (ρ r).asModule),
        TauCeti.Representation.primitiveCentralIdempotent (ρ r) :=
  mapRingHom_centralLift_eq_sum_primitiveCentralIdempotent hπ hI ρ hb
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit hind hexh

end HenselianSplitExpansion

section SplitNonempty

variable {R F : Type*} {K : Type u} {G : Type v} [CommRing R] [CommRing F] [Algebra R F]
  [Field K] [Algebra R K] [Group G] [Finite G] {I : Ideal R} [HenselianRing R I]
  (hπ : Function.Surjective (algebraMap R F)) (hI : RingHom.ker (algebraMap R F) = I)
  {J : Type*} [Finite J] {U : J → Type w} [∀ r, AddCommGroup (U r)] [∀ r, Module K (U r)]
  (ρ : ∀ r, Representation K G (U r)) [∀ r, (ρ r).IsIrreducible] [Algebra.IsSchurSplit K K[G]]

/-- Every nonzero central idempotent over Schur-split `K[G]` (`IsUnit (Nat.card G : K)`) admits at
least one irreducible constituent from any exhaustive pairwise-inequivalent family. -/
theorem exists_belongsToBlock_of_ne_zero (hG : IsUnit (Nat.card G : K))
    (hind : Pairwise fun r s ↦ IsEmpty ((ρ r).Equiv (ρ s)))
    (hexh : ∀ {W : Type u} [AddCommGroup W] [Module K W] (σ : Representation K G W),
      σ.IsIrreducible → ∃ r, Nonempty (σ.Equiv (ρ r)))
    {e : K[G]} (he : e ∈ TauCeti.centralIdempotents K[G]) (he0 : e ≠ 0) :
    ∃ r : J, BelongsToBlock e (ρ r).asModule := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite J
  by_contra! hnone; apply he0
  rw [eq_sum_primitiveCentralIdempotent_filter_belongsToBlock ρ hG hind hexh he]
  exact Finset.sum_eq_zero fun r hr ↦ ((hnone r) (Finset.mem_filter.mp hr).2).elim

/-- **Non-emptiness of `Irr(B)`**: when `b` is a block idempotent of `F[G]` and `algebraMap R K` is
injective, at least one irreducible `K[G]`-representation belongs to the lifted block idempotent. -/
theorem exists_belongsToBlock_mapRingHom_centralLift
    (hK : Function.Injective (algebraMap R K)) {b : F[G]} (hb : Ring.IsBlockIdempotent b)
    (hG : IsUnit (Nat.card G : K)) (hind : Pairwise fun r s ↦ IsEmpty ((ρ r).Equiv (ρ s)))
    (hexh : ∀ {W : Type u} [AddCommGroup W] [Module K W] (σ : Representation K G W),
      σ.IsIrreducible → ∃ r, Nonempty (σ.Equiv (ρ r))) :
    ∃ r : J, BelongsToBlock
      (mapRingHom G (algebraMap R K) (centralLift hπ hI hb.mem_centralIdempotents))
      (ρ r).asModule := by
  have hlift := (Ring.isBlockIdempotent_centralLift_iff hπ hI hb.mem_centralIdempotents).mpr hb
  exact exists_belongsToBlock_of_ne_zero ρ hG hind hexh
    (mapRingHom_mem_centralIdempotents_of (algebraMap R K)
      (centralLift_mem_centralIdempotents hπ hI hb.mem_centralIdempotents))
    fun h0 ↦ hlift.ne_zero (mapRingHom_injective_of hK (h0.trans (map_zero _).symm))

/-- Characteristic-zero specialization of `exists_belongsToBlock_mapRingHom_centralLift`. -/
theorem exists_belongsToBlock_mapRingHom_centralLift_of_charZero
    (hK : Function.Injective (algebraMap R K)) {b : F[G]} (hb : Ring.IsBlockIdempotent b)
    [CharZero K] (hind : Pairwise fun r s ↦ IsEmpty ((ρ r).Equiv (ρ s)))
    (hexh : ∀ {W : Type u} [AddCommGroup W] [Module K W] (σ : Representation K G W),
      σ.IsIrreducible → ∃ r, Nonempty (σ.Equiv (ρ r))) :
    ∃ r : J, BelongsToBlock
      (mapRingHom G (algebraMap R K) (centralLift hπ hI hb.mem_centralIdempotents))
      (ρ r).asModule :=
  exists_belongsToBlock_mapRingHom_centralLift hπ hI ρ hK hb
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit hind hexh

end SplitNonempty

end MonoidAlgebra

/-! ### 2. Block Orthogonality of Decomposition and Cartan Matrices and Cartan Indecomposability -/

/-- Distinct block idempotents in any ring are mutually orthogonal. -/
theorem Ring.IsBlockIdempotent.mul_eq_zero_of_ne {A : Type*} [Ring A] {b b' : A}
    (hb : Ring.IsBlockIdempotent b) (hb' : Ring.IsBlockIdempotent b') (hne : b ≠ b') :
    b * b' = 0 := by
  by_contra hmul
  have hcomm := TauCeti.mul_comm_of_mem_centralIdempotents hb.mem_centralIdempotents b'
  have h1 := (hb.mul_eq_zero_or_eq hb'.mem_centralIdempotents).resolve_left (hcomm ▸ hmul)
  have h2 := (hb'.mul_eq_zero_or_eq hb.mem_centralIdempotents).resolve_left hmul
  exact hne (h1.symm.trans (hcomm.symm.trans h2))

namespace MonoidAlgebra

/-- Every `k[G]`-linear map between modules belonging to orthogonal elements `b, b' : k[G]`
(`b * b' = 0`) vanishes identically. -/
theorem subsingleton_linearMap_of_belongsToBlock {k G M N : Type*} [Semiring k] [Monoid G]
    [AddCommMonoid M] [Module k[G] M] [AddCommMonoid N] [Module k[G] N] {b b' : k[G]}
    (horth : b * b' = 0) (hM : BelongsToBlock b M) (hN : BelongsToBlock b' N) :
    Subsingleton (M →ₗ[k[G]] N) := by
  rw [belongsToBlock_iff] at hM hN
  refine ⟨fun φ ψ ↦ LinearMap.ext fun m ↦ ?_⟩
  have hzero : ∀ θ : M →ₗ[k[G]] N, θ m = 0 := fun θ ↦ by
    calc θ m = θ (b • m) := by rw [hM m]
      _ = b • (b' • θ m) := by rw [θ.map_smul, hN (θ m)]
      _ = 0 := by rw [← mul_smul, horth, zero_smul]
  exact (hzero φ).trans (hzero ψ).symm

/-- Every `k[G]`-linear map between modules belonging to distinct block idempotents `b ≠ b'`
vanishes identically. -/
theorem subsingleton_linearMap_of_isBlockIdempotent_ne {k G M N : Type*} [Ring k] [Monoid G]
    [AddCommMonoid M] [Module k[G] M] [AddCommMonoid N] [Module k[G] N] {b b' : k[G]}
    (hb : Ring.IsBlockIdempotent b) (hb' : Ring.IsBlockIdempotent b') (hne : b ≠ b')
    (hM : BelongsToBlock b M) (hN : BelongsToBlock b' N) :
    Subsingleton (M →ₗ[k[G]] N) :=
  subsingleton_linearMap_of_belongsToBlock (hb.mul_eq_zero_of_ne hb' hne) hM hN

/-- A projective cover `f : P →ₗ[k[G]] S` of a simple `k[G]`-module `S` belongs to a central
idempotent `b` if and only if `S` belongs to `b`. -/
theorem belongsToBlock_of_isProjectiveCover_iff {k G P S : Type*} [Ring k] [Monoid G]
    [AddCommGroup P] [Module k[G] P] [AddCommGroup S] [Module k[G] S] [IsSimpleModule k[G] S]
    {b : k[G]} (hb : b ∈ TauCeti.centralIdempotents k[G]) {f : P →ₗ[k[G]] S}
    (hf : TauCeti.IsProjectiveCover f) :
    BelongsToBlock b P ↔ BelongsToBlock b S := by
  refine ⟨fun hP ↦ belongsToBlock_iff.mpr fun s ↦ ?_, fun hS ↦
    (belongsToBlock_or_smul_eq_zero_of_isIndecomposableModule hb
      hf.isIndecomposableModule).resolve_right fun h0 ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := hf.surjective s; rw [← f.map_smul, belongsToBlock_iff.mp hP p]
  · have := IsSimpleModule.nontrivial k[G] S
    obtain ⟨s, hs⟩ := exists_ne (0 : S); obtain ⟨p, rfl⟩ := hf.surjective s
    exact hs ((belongsToBlock_iff.mp hS (f p)).symm.trans (by rw [← f.map_smul, h0 p, map_zero]))

private theorem jordanHolderMultiplicity_eq_zero_of_isProjectiveCover {F G P M S : Type*} [Field F]
    [Group G] [AddCommGroup P] [Module F[G] P] [AddCommGroup M] [Module F M] [Module F[G] M]
    [IsScalarTower F F[G] M] [FiniteDimensional F M] [IsNoetherian F[G] M] [IsArtinian F[G] M]
    [AddCommGroup S] [Module F S] [Module F[G] S] [IsScalarTower F F[G] S] [FiniteDimensional F S]
    [IsSimpleModule F[G] S]
    {b : F[G]} (hb : b ∈ TauCeti.centralIdempotents F[G]) (hM : BelongsToBlock b M)
    (hS : ¬ BelongsToBlock b S) {f : P →ₗ[F[G]] S} (hf : TauCeti.IsProjectiveCover f) :
    TauCeti.jordanHolderMultiplicity F[G] M S = 0 := by
  have hP0 := (belongsToBlock_or_smul_eq_zero_of_isIndecomposableModule hb
    hf.isIndecomposableModule).resolve_left
      (mt (belongsToBlock_of_isProjectiveCover_iff hb hf).mp hS)
  have hP1 : BelongsToBlock (1 - b) P :=
    belongsToBlock_iff.mpr fun p ↦ by rw [sub_smul, one_smul, hP0 p, sub_zero]
  have horth : (1 - b) * b = 0 := by
    rw [sub_mul, one_mul, (TauCeti.isIdempotentElem_of_mem_centralIdempotents hb).eq, sub_self]
  have : Subsingleton (P →ₗ[F[G]] M) := subsingleton_linearMap_of_belongsToBlock horth hP1 hM
  have hmul := hf.finrank_linearMap_eq_jordanHolderMultiplicity_mul_finrank_end (k := F) M
  rw [Module.finrank_zero_of_subsingleton] at hmul
  exact (mul_eq_zero.mp hmul.symm).resolve_right
    (TauCeti.finrank_end_pos (k := F) (A := F[G]) (S := S)).ne'

/-- For `b ∈ TauCeti.centralIdempotents F[G]`, if `M` belongs to `b` and simple `S` does not belong
to `b`, then `[M : S] = 0`. -/
theorem jordanHolderMultiplicity_eq_zero_of_belongsToBlock {F G M S : Type*} [Field F] [Group G]
    [Finite G] [AddCommGroup M] [Module F[G] M] [IsNoetherian F[G] M] [IsArtinian F[G] M]
    [AddCommGroup S] [Module F[G] S] [IsSimpleModule F[G] S] {b : F[G]}
    (hb : b ∈ TauCeti.centralIdempotents F[G]) (hM : BelongsToBlock b M)
    (hS : ¬ BelongsToBlock b S) :
    TauCeti.jordanHolderMultiplicity F[G] M S = 0 := by
  let _ := Fintype.ofFinite G
  have : Module.Finite F F[G] := .of_basis (MonoidAlgebra.basis G F)
  let _ := Module.restrictScalars F F[G] M; have := IsScalarTower.restrictScalars F F[G] M
  let _ := Module.restrictScalars F F[G] S; have := IsScalarTower.restrictScalars F F[G] S
  have : FiniteDimensional F M := Module.Finite.trans F[G] M
  have := IsSimpleModule.nontrivial F[G] S; obtain ⟨s, hs⟩ := exists_ne (0 : S)
  have : Module.Finite F[G] S := ⟨⟨{s}, by
    simpa using (eq_bot_or_eq_top (Submodule.span F[G] {s})).resolve_left fun hb0 ↦
      hs ((Submodule.mem_bot F[G]).mp (hb0 ▸ Submodule.mem_span_singleton_self s))⟩⟩
  have : FiniteDimensional F S := Module.Finite.trans F[G] S
  obtain ⟨P, hf⟩ := TauCeti.exists_isProjectiveCover_of_finite F F[G] S
  exact jordanHolderMultiplicity_eq_zero_of_isProjectiveCover (P := P) hb hM hS hf

/-- For distinct block idempotents `b ≠ b'` of `F[G]`, if `M` belongs to `b` and simple `S` belongs
to `b'`, then `[M : S] = 0`. -/
theorem jordanHolderMultiplicity_eq_zero_of_isBlockIdempotent_ne {F G M S : Type*} [Field F]
    [Group G] [Finite G] [AddCommGroup M] [Module F[G] M] [IsNoetherian F[G] M] [IsArtinian F[G] M]
    [AddCommGroup S] [Module F[G] S] [IsSimpleModule F[G] S] {b b' : F[G]}
    (hb : Ring.IsBlockIdempotent b) (hb' : Ring.IsBlockIdempotent b') (hne : b ≠ b')
    (hM : BelongsToBlock b M) (hS : BelongsToBlock b' S) :
    TauCeti.jordanHolderMultiplicity F[G] M S = 0 := by
  refine jordanHolderMultiplicity_eq_zero_of_belongsToBlock hb.mem_centralIdempotents hM fun hbS ↦
    ?_
  have := IsSimpleModule.nontrivial F[G] S
  have := subsingleton_linearMap_of_isBlockIdempotent_ne hb hb' hne hbS hS
  exact one_ne_zero (α := Module.End F[G] S) (Subsingleton.elim _ _)

/-- **Non-emptiness of `IBr(B)` in an exhaustive simple family**: for every block idempotent `b` of
`k[G]`, at least one member of `S : I → FGModuleCat k[G]` belongs to `b`. -/
theorem exists_belongsToBlock_of_isExhaustiveSimpleFamily {k G : Type u} {I : Type*} [Ring k]
    [Monoid G] (S : I → FGModuleCat.{u} k[G]) (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S)
    {b : k[G]} (hb : Ring.IsBlockIdempotent b) :
    ∃ i : I, BelongsToBlock b (S i) := by
  obtain ⟨𝔪, hsimp, hbQ⟩ := exists_isSimpleModule_belongsToBlock hb
  have : Module.Finite k[G] (k[G] ⧸ 𝔪) := Module.Finite.of_surjective 𝔪.mkQ 𝔪.mkQ_surjective
  obtain ⟨i, ⟨e⟩⟩ := (TauCeti.isExhaustiveSimpleFamily_iff S).mp hSexhaustive
    (FGModuleCat.of k[G] (k[G] ⧸ 𝔪)) hsimp
  exact ⟨i, belongsToBlock_iff.mpr fun s ↦
    e.symm.injective (by rw [e.symm.map_smul, belongsToBlock_iff.mp hbQ (e.symm s)])⟩

end MonoidAlgebra

namespace TauCeti

section CartanOrthogonalityAndIndecomposability

variable {F G : Type u} {I : Type*} [Field F] [Group G] [Finite G] [IsArtinianRing F[G]]
  (P : I → (finiteProjectiveModules F[G]).FullSubcategory)
  (S : I → FGModuleCat.{u} F[G]) [∀ i, IsSimpleModule F[G] (S i)]
  (hind : ∀ i, IsIndecomposableModule F[G] (P i).obj)
  (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[F[G]] ↥(P j).obj))
  (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
  (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[F[G]] S j))
  (hSexhaustive : IsExhaustiveSimpleFamily S)

omit [IsArtinianRing F[G]] [∀ i, IsSimpleModule F[G] (S i)] [Finite G] in
/-- Projective modules belonging to distinct block idempotents `b ≠ b'` have trivial homomorphism
space. -/
theorem subsingleton_linearMap_proj_of_belongsToBlock {b b' : F[G]}
    (hb : Ring.IsBlockIdempotent b) (hb' : Ring.IsBlockIdempotent b') (hne : b ≠ b') {i j : I}
    (hPi : MonoidAlgebra.BelongsToBlock b (P i).obj)
    (hPj : MonoidAlgebra.BelongsToBlock b' (P j).obj) :
    Subsingleton ((P i).obj →ₗ[F[G]] (P j).obj) :=
  MonoidAlgebra.subsingleton_linearMap_of_isBlockIdempotent_ne hb hb' hne hPi hPj

/-- **Block Orthogonality of the Cartan Matrix (projective-column form)**: for `b ≠ b'` block
idempotents of `F[G]`, if `S i` belongs to `b` and `P j` belongs to `b'`, then `C i j = 0`. -/
theorem cartanMatrix_eq_zero_of_belongsToBlock_proj [Fintype I] {b b' : F[G]}
    (hb : Ring.IsBlockIdempotent b) (hb' : Ring.IsBlockIdempotent b') (hne : b ≠ b') {i j : I}
    (hSi : MonoidAlgebra.BelongsToBlock b (S i))
    (hPj : MonoidAlgebra.BelongsToBlock b' (P j).obj) :
    cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j = 0 := by
  rw [cartanMatrix_apply]
  have : Module.Finite F[G] (P j).obj := (finiteProjectiveModules_iff.mp (P j).property).1
  exact mod_cast MonoidAlgebra.jordanHolderMultiplicity_eq_zero_of_isBlockIdempotent_ne
    hb' hb hne.symm hPj hSi

/-- **Block Orthogonality of the Cartan Matrix**: when `P k ↠ S k` are projective covers, for
distinct block idempotents `b ≠ b'`, `S i ∈ IBr(b)` and `S j ∈ IBr(b')` imply `C i j = 0`. -/
theorem cartanMatrix_eq_zero_of_belongsToBlock [Fintype I]
    {f : ∀ k, (P k).obj →ₗ[F[G]] S k} (hf : ∀ k, IsProjectiveCover (f k))
    {b b' : F[G]} (hb : Ring.IsBlockIdempotent b) (hb' : Ring.IsBlockIdempotent b') (hne : b ≠ b')
    {i j : I} (hSi : MonoidAlgebra.BelongsToBlock b (S i))
    (hSj : MonoidAlgebra.BelongsToBlock b' (S j)) :
    cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j = 0 :=
  cartanMatrix_eq_zero_of_belongsToBlock_proj P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
    hb hb' hne hSi
    ((MonoidAlgebra.belongsToBlock_of_isProjectiveCover_iff hb'.mem_centralIdempotents (hf j)).mpr
      hSj)

private theorem nonempty_linearEquiv_of_surjective_projective {A M N : Type*} [Ring A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module.Projective A N]
    [Nontrivial N] (hM : IsIndecomposableModule A M) {h : M →ₗ[A] N}
    (hh : Function.Surjective h) : Nonempty (M ≃ₗ[A] N) := by
  obtain ⟨σ, hσ⟩ := h.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hh)
  have hidem : IsIdempotentElem (σ ∘ₗ h : Module.End A M) := by
    change (σ ∘ₗ h) ∘ₗ (σ ∘ₗ h) = σ ∘ₗ h
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc h σ h, hσ, LinearMap.id_comp]
  have h1 : (σ ∘ₗ h : Module.End A M) = 1 :=
    (hM.eq_zero_or_eq_one_of_isIdempotentElem hidem).resolve_left fun h0 ↦
      one_ne_zero (α := Module.End A N) <| by
        calc (1 : Module.End A N) = (h ∘ₗ σ) ∘ₗ (h ∘ₗ σ) := by rw [hσ, LinearMap.id_comp]; rfl
          _ = h ∘ₗ (σ ∘ₗ h) ∘ₗ σ := by rw [LinearMap.comp_assoc, LinearMap.comp_assoc]
          _ = 0 := by rw [h0]; simp
  exact ⟨LinearEquiv.ofLinearMap h σ hσ h1⟩

/-- **Indecomposability of the Block Cartan Matrix $C_B$**: for any block idempotent `b` of `F[G]`
and projective covers `f k : (P k).obj →ₗ[F[G]] S k`, `{i : I | BelongsToBlock b (S i)}` admits no
partition into two nonempty disjoint subsets `I₁, I₂` with vanishing cross-block Cartan entries. -/
theorem not_exists_partition_cartanMatrix_eq_zero_of_isBlockIdempotent [Fintype I]
    {f : ∀ k, (P k).obj →ₗ[F[G]] S k} (hf : ∀ k, IsProjectiveCover (f k))
    {b : F[G]} (hb : Ring.IsBlockIdempotent b) :
    ¬ ∃ I₁ I₂ : Set I, I₁.Nonempty ∧ I₂.Nonempty ∧ Disjoint I₁ I₂ ∧
      I₁ ∪ I₂ = {i : I | MonoidAlgebra.BelongsToBlock b (S i)} ∧
      ∀ i ∈ I₁, ∀ j ∈ I₂,
        cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j = 0 ∧
          cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive j i = 0 := by
  classical
  rintro ⟨I₁, I₂, ⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩, hdisj, hunion, hzero⟩
  let _ := Fintype.ofFinite G
  have : Module.Finite F F[G] := .of_basis (MonoidAlgebra.basis G F)
  obtain ⟨n, e, he, hprim⟩ := exists_completeOrthogonalIdempotents_isPrimitiveIdempotent F[G]
  let L : Fin n → Ideal F[G] := fun k ↦ Ideal.span {e k}
  have hLproj : ∀ k, Module.Projective F[G] (L k) := fun k ↦
    Module.Projective.of_split (L k).subtype
      { toFun := fun a ↦ ⟨a * e k, Ideal.mul_mem_left _ a (Ideal.mem_span_singleton_self _)⟩
        map_add' := fun a₁ a₂ ↦ Subtype.ext (add_mul a₁ a₂ (e k))
        map_smul' := fun r a ↦ Subtype.ext (mul_assoc r a (e k)) }
      (LinearMap.ext fun x ↦ Subtype.ext ((mem_span_singleton_iff_mul_eq_self
          (he.idem k)).mp x.property))
  let Lobj : Fin n → (finiteProjectiveModules F[G]).FullSubcategory := fun k ↦
    ⟨ModuleCat.of F[G] (L k), finiteProjectiveModules_iff.mpr ⟨inferInstance, hLproj k⟩⟩
  have hLex : ∀ k, ∃ i : I, Nonempty ((L k : Type u) ≃ₗ[F[G]] (P i).obj) := fun k ↦
    (isExhaustiveIndecomposableProjectiveFamily_iff P).mp hPexhaustive (Lobj k)
      (hprim k).isIndecomposableModule
  let idx : Fin n → I := fun k ↦ (hLex k).choose
  let eLP : ∀ k, (L k : Type u) ≃ₗ[F[G]] (P (idx k)).obj := fun k ↦ (hLex k).choose_spec.some
  have hidx_surj : Function.Surjective idx := fun i ↦ by
    obtain ⟨k, g, hg⟩ := he.exists_surjective_of_isSimpleModule (S i)
    have := hLproj k; obtain ⟨h, -, hh⟩ := (hf i).exists_surjective hg
    have := (hind i).nontrivial; have := (finiteProjectiveModules_iff.mp (P i).property).2
    obtain ⟨eLi⟩ := nonempty_linearEquiv_of_surjective_projective
      (hprim k).isIndecomposableModule hh
    exact ⟨k, by_contra fun hne ↦ (hPnoniso hne).elim ((eLP k).symm.trans eLi)⟩
  have htr : ∀ k, MonoidAlgebra.BelongsToBlock b (L k) ↔
      MonoidAlgebra.BelongsToBlock b (S (idx k)) := fun k ↦ by
    rw [← MonoidAlgebra.belongsToBlock_of_isProjectiveCover_iff
      hb.mem_centralIdempotents (hf (idx k)),
      MonoidAlgebra.belongsToBlock_iff, MonoidAlgebra.belongsToBlock_iff]
    exact ⟨fun h x ↦ (eLP k).symm.injective (by rw [(eLP k).symm.map_smul, h ((eLP k).symm x)]),
      fun h x ↦ (eLP k).injective (by rw [(eLP k).map_smul, h (eLP k x)])⟩
  have hLk_iff : ∀ k, MonoidAlgebra.BelongsToBlock b (S (idx k)) ↔ b * e k = e k := fun k ↦ by
    rw [← htr k, MonoidAlgebra.belongsToBlock_iff]
    refine ⟨fun h ↦ congrArg Subtype.val (h ⟨e k, Ideal.mem_span_singleton_self _⟩), fun h x ↦ ?_⟩
    apply Subtype.ext; change b * x.val = x.val
    rw [← (mem_span_singleton_iff_mul_eq_self (he.idem k)).mp x.property, ← mul_assoc,
      mul_comm_of_mem_centralIdempotents hb.mem_centralIdempotents x.val, mul_assoc, h]
  have hLk_zero : ∀ k, ¬ MonoidAlgebra.BelongsToBlock b (S (idx k)) → b * e k = 0 :=
    fun k hnot ↦ congrArg Subtype.val <|
      ((MonoidAlgebra.belongsToBlock_or_smul_eq_zero_of_isIndecomposableModule
        hb.mem_centralIdempotents (hprim k).isIndecomposableModule).resolve_left
          (mt (htr k).mp hnot)) ⟨e k, Ideal.mem_span_singleton_self _⟩
  have hhom_zero : ∀ k l,
      cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive (idx k) (idx l) = 0 →
      ∀ x : F[G], e k * x * e l = 0 := fun k l hC x ↦ by
    let _ := Module.restrictScalars F F[G] (P (idx l)).obj
    have := IsScalarTower.restrictScalars F F[G] (P (idx l)).obj
    let _ := Module.restrictScalars F F[G] (P (idx k)).obj
    have := IsScalarTower.restrictScalars F F[G] (P (idx k)).obj
    let _ := Module.restrictScalars F F[G] (S (idx k))
    have := IsScalarTower.restrictScalars F F[G] (S (idx k))
    have := (finiteProjectiveModules_iff.mp (P (idx l)).property).1
    have := (finiteProjectiveModules_iff.mp (P (idx k)).property).1
    have := (finiteProjectiveModules_iff.mp (P (idx k)).property).2
    have : FiniteDimensional F (P (idx l)).obj := Module.Finite.trans F[G] (P (idx l)).obj
    have : FiniteDimensional F (P (idx k)).obj := Module.Finite.trans F[G] (P (idx k)).obj
    have hjh0 : jordanHolderMultiplicity F[G] (P (idx l)).obj (S (idx k)) = 0 :=
      Int.ofNat_inj.mp ((cartanMatrix_apply ..).symm.trans hC)
    have hfr : Module.finrank F ((P (idx k)).obj →ₗ[F[G]] (P (idx l)).obj) = 0 := by
      rw [(hf (idx k)).finrank_linearMap_eq_jordanHolderMultiplicity_mul_finrank_end (k := F),
        hjh0, zero_mul]
    have : Module.Finite F ((P (idx k)).obj →ₗ[F[G]] (P (idx l)).obj) :=
      Module.Finite.linearMap_of_projective
    have : Subsingleton ((P (idx k)).obj →ₗ[F[G]] (P (idx l)).obj) :=
      Module.finrank_zero_iff.mp hfr
    let ψ : L k →ₗ[F[G]] L l :=
      { toFun := fun y ↦ ⟨y.val * x * e l, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)⟩
        map_add' := fun y₁ y₂ ↦ Subtype.ext <| by simp only [Submodule.coe_add, add_mul]
        map_smul' := fun a y ↦ Subtype.ext <| by
          change (a * y.val) * x * e l = a * (y.val * x * e l); simp only [mul_assoc] }
    have hψ0 : (eLP l).toLinearMap ∘ₗ ψ ∘ₗ (eLP k).symm.toLinearMap = 0 := Subsingleton.elim _ _
    exact congrArg Subtype.val <| (eLP l).injective <| by
      simpa using LinearMap.congr_fun hψ0 (eLP k ⟨e k, Ideal.mem_span_singleton_self _⟩)
  let K₁ : Finset (Fin n) := Finset.univ.filter fun k ↦ idx k ∈ I₁
  let K₂ : Finset (Fin n) := Finset.univ.filter fun k ↦ idx k ∈ I₂
  let c₁ : F[G] := ∑ k ∈ K₁, e k; let c₂ : F[G] := ∑ k ∈ K₂, e k
  have hKdisj : Disjoint K₁ K₂ := Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦
    hdisj.le_bot ⟨(Finset.mem_filter.mp hk₁).2, (Finset.mem_filter.mp hk₂).2⟩
  have hKunion : K₁ ∪ K₂ =
      Finset.univ.filter (fun k ↦ MonoidAlgebra.BelongsToBlock b (S (idx k))) := by
    ext k; simp only [K₁, K₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    change idx k ∈ I₁ ∪ I₂ ↔ _; rw [hunion]; rfl
  have hc_sum : c₁ + c₂ = b := by
    change ∑ k ∈ K₁, e k + ∑ k ∈ K₂, e k = b; rw [← Finset.sum_union hKdisj, hKunion]; symm
    calc b = b * ∑ k, e k := by rw [he.complete, mul_one]
      _ = ∑ k, b * e k := Finset.mul_sum _ _ _
      _ = ∑ k, if MonoidAlgebra.BelongsToBlock b (S (idx k)) then e k else 0 :=
          Finset.sum_congr rfl fun k _ ↦ by
            by_cases hk : MonoidAlgebra.BelongsToBlock b (S (idx k))
            · rw [ite_eq_left hk, (hLk_iff k).mp hk]
            · rw [ite_eq_right hk, hLk_zero k hk]
      _ = ∑ k ∈ Finset.univ.filter (fun k ↦ MonoidAlgebra.BelongsToBlock b (S (idx k))), e k := by
          rw [Finset.sum_filter]
  have hc_mul : c₁ * c₂ = 0 := by
    change (∑ k ∈ K₁, e k) * (∑ l ∈ K₂, e l) = 0; rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun k hk ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun l hl ↦
      he.ortho fun hkl ↦ Finset.disjoint_left.mp hKdisj hk (hkl ▸ hl)
  have hidem_sub : ∀ K : Finset (Fin n), IsIdempotentElem (∑ k ∈ K, e k) := fun K ↦ by
    change (∑ k ∈ K, e k) * (∑ l ∈ K, e l) = ∑ k ∈ K, e k; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single k (fun l _ hlk ↦ he.ortho hlk.symm)
      (fun hnot ↦ (hnot hk).elim), (he.idem k).eq]
  have hcross₁ : ∀ k ∈ K₁, ∀ l ∉ K₁, ∀ x : F[G], e k * x * e l = 0 := fun k hk l hl x ↦ by
    have hk_in : idx k ∈ I₁ := (Finset.mem_filter.mp hk).2
    have hk_b : MonoidAlgebra.BelongsToBlock b (S (idx k)) := by
      have : idx k ∈ I₁ ∪ I₂ := Or.inl hk_in; rwa [hunion] at this
    by_cases hl_b : MonoidAlgebra.BelongsToBlock b (S (idx l))
    · have hl_u : idx l ∈ I₁ ∪ I₂ := by rwa [hunion]
      have hl_in : idx l ∈ I₂ := hl_u.resolve_left fun h1 ↦ hl (Finset.mem_filter.mpr ⟨by simp, h1⟩)
      exact hhom_zero k l (hzero (idx k) hk_in (idx l) hl_in).1 x
    · calc e k * x * e l = (b * e k) * x * e l := by rw [(hLk_iff k).mp hk_b]
        _ = e k * x * (b * e l) := by
            rw [mul_assoc b (e k) x,
              mul_comm_of_mem_centralIdempotents hb.mem_centralIdempotents (e k * x), mul_assoc]
        _ = 0 := by rw [hLk_zero l hl_b, mul_zero]
  have hcross₂ : ∀ k ∉ K₁, ∀ l ∈ K₁, ∀ x : F[G], e k * x * e l = 0 := fun k hk l hl x ↦ by
    have hl_in : idx l ∈ I₁ := (Finset.mem_filter.mp hl).2
    have hl_b : MonoidAlgebra.BelongsToBlock b (S (idx l)) := by
      have : idx l ∈ I₁ ∪ I₂ := Or.inl hl_in; rwa [hunion] at this
    by_cases hk_b : MonoidAlgebra.BelongsToBlock b (S (idx k))
    · have hk_u : idx k ∈ I₁ ∪ I₂ := by rwa [hunion]
      have hk_in : idx k ∈ I₂ := hk_u.resolve_left fun h1 ↦ hk (Finset.mem_filter.mpr ⟨by simp, h1⟩)
      exact hhom_zero k l (hzero (idx l) hl_in (idx k) hk_in).2 x
    · calc e k * x * e l = e k * x * (b * e l) := by rw [(hLk_iff l).mp hl_b]
        _ = (b * e k) * x * e l := by
            rw [← mul_assoc (e k * x) b (e l),
              ← mul_comm_of_mem_centralIdempotents hb.mem_centralIdempotents (e k * x),
              ← mul_assoc b (e k) x]
        _ = 0 := by rw [hLk_zero k hk_b, zero_mul, zero_mul]
  have hc₁_comm : ∀ x : F[G], x * c₁ = c₁ * x := fun x ↦ by
    have hL : c₁ * x = ∑ k ∈ K₁, ∑ l ∈ K₁, e k * x * e l := by
      calc c₁ * x = (∑ k ∈ K₁, e k) * x * ∑ l, e l := by rw [he.complete, mul_one]
        _ = ∑ k ∈ K₁, ∑ l, e k * x * e l := by
            rw [Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
        _ = ∑ k ∈ K₁, ∑ l ∈ K₁, e k * x * e l := Finset.sum_congr rfl fun k hk ↦ by
            rw [← Finset.sum_subset (Finset.subset_univ K₁) fun l _ hl ↦ hcross₁ k hk l hl x]
    have hR : x * c₁ = ∑ k ∈ K₁, ∑ l ∈ K₁, e k * x * e l := by
      calc x * c₁ = (∑ k, e k) * x * ∑ l ∈ K₁, e l := by rw [he.complete, one_mul]
        _ = ∑ k, ∑ l ∈ K₁, e k * x * e l := by
            rw [Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
        _ = ∑ k ∈ K₁, ∑ l ∈ K₁, e k * x * e l := by
            rw [← Finset.sum_subset (Finset.subset_univ K₁) fun k _ hk ↦
              Finset.sum_eq_zero fun l hl ↦ hcross₂ k hk l hl x]
    exact hR.trans hL.symm
  have hc₁_cent : c₁ ∈ centralIdempotents F[G] :=
    mem_centralIdempotents.mpr ⟨hidem_sub K₁, Subring.mem_center_iff.mpr hc₁_comm⟩
  have hc₂_cent : c₂ ∈ centralIdempotents F[G] :=
    mem_centralIdempotents.mpr ⟨hidem_sub K₂, Subring.mem_center_iff.mpr fun x ↦ by
      rw [eq_sub_of_add_eq' hc_sum, mul_sub, sub_mul,
        (mul_comm_of_mem_centralIdempotents hb.mem_centralIdempotents x).symm, hc₁_comm x]⟩
  obtain ⟨k₁, hk₁_eq⟩ := hidx_surj i₁; obtain ⟨k₂, hk₂_eq⟩ := hidx_surj i₂
  have hne_of : ∀ (K : Finset (Fin n)) (k₀ : Fin n), k₀ ∈ K → (∑ k ∈ K, e k) ≠ 0 :=
    fun K k₀ hk₀ h0 ↦ (hprim k₀).ne_zero <| by
      have hmul0 := congrArg (· * e k₀) h0; rw [zero_mul] at hmul0
      exact (hmul0.symm.trans <| by
        rw [Finset.sum_mul, Finset.sum_eq_single k₀ (fun k _ hk ↦ he.ortho hk)
          (fun hnot ↦ (hnot hk₀).elim), (he.idem k₀).eq]).symm
  exact (hb.2.2 c₁ c₂ hc₁_cent hc₂_cent hc_mul hc_sum).elim
    (hne_of K₁ k₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₁_eq ▸ hi₁⟩))
    (hne_of K₂ k₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₂_eq ▸ hi₂⟩))

/-- When the block submatrix of `cartanMatrix` for `b` is diagonal, there is a unique index `i : I`
whose simple module `S i` belongs to `b`. -/
@[instance_reducible]
noncomputable def uniqueBelongsToBlockOfCartanMatrixDiagonal [Fintype I]
    {f : ∀ k, (P k).obj →ₗ[F[G]] S k} (hf : ∀ k, IsProjectiveCover (f k))
    {b : F[G]} (hb : Ring.IsBlockIdempotent b)
    (hdiag : ∀ i j, MonoidAlgebra.BelongsToBlock b (S i) → MonoidAlgebra.BelongsToBlock b (S j) →
      i ≠ j → cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j = 0) :
    Unique {i : I // MonoidAlgebra.BelongsToBlock b (S i)} := by
  have hsub : Subsingleton {i : I // MonoidAlgebra.BelongsToBlock b (S i)} := by
    refine ⟨fun ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ ↦ Subtype.ext (by_contra fun hne ↦ ?_)⟩
    apply not_exists_partition_cartanMatrix_eq_zero_of_isBlockIdempotent P S hind hPnoniso
      hPexhaustive hSnoniso hSexhaustive hf hb
    refine ⟨{i₁}, {i : I | MonoidAlgebra.BelongsToBlock b (S i)} \ {i₁}, ⟨i₁, rfl⟩,
      ⟨i₂, hi₂, Ne.symm hne⟩, Set.disjoint_sdiff_right, ?_, fun i hi j hj ↦ ?_⟩
    · ext i; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1 ▸ hi₁) And.left, fun hbS ↦ by tauto⟩
    · rw [Set.mem_singleton_iff] at hi; subst i
      exact ⟨hdiag i₁ j hi₁ hj.1 (Ne.symm hj.2), hdiag j i₁ hj.1 hi₁ hj.2⟩
  let hex := MonoidAlgebra.exists_belongsToBlock_of_isExhaustiveSimpleFamily S hSexhaustive hb
  exact @uniqueOfSubsingleton _ hsub ⟨hex.choose, hex.choose_spec⟩

/-- **Diagonal Block Cartan Corollary ($l(B) = 1$)**: if the block Cartan matrix $C_B$ of a block
idempotent `b` is diagonal, then `Nat.card {i : I // BelongsToBlock b (S i)} = 1`. -/
theorem card_belongsToBlock_eq_one_of_cartanMatrix_diagonal [Fintype I]
    {f : ∀ k, (P k).obj →ₗ[F[G]] S k} (hf : ∀ k, IsProjectiveCover (f k))
    {b : F[G]} (hb : Ring.IsBlockIdempotent b)
    (hdiag : ∀ i j, MonoidAlgebra.BelongsToBlock b (S i) → MonoidAlgebra.BelongsToBlock b (S j) →
      i ≠ j → cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j = 0) :
    Nat.card {i : I // MonoidAlgebra.BelongsToBlock b (S i)} = 1 :=
  let _ := uniqueBelongsToBlockOfCartanMatrixDiagonal P S hind hPnoniso hPexhaustive hSnoniso
    hSexhaustive hf hb hdiag
  Nat.card_unique

end CartanOrthogonalityAndIndecomposability

section DecompositionOrthogonality

variable {R K F G : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [HenselianRing R (IsLocalRing.maximalIdeal R)] [Field K] [Algebra R K] [IsFractionRing R K]
  [Field F] [Algebra R F] [Group G] [Finite G]

omit [IsDomain R] [IsDiscreteValuationRing R] [HenselianRing R (IsLocalRing.maximalIdeal R)]
  [IsFractionRing R K] [Field F] [Algebra R F] [Finite G] in
private theorem asAlgebraHom_subrepresentation_apply {W : Type u} [AddCommGroup W] [Module R W]
    [Module K W] [IsScalarTower R K W] (ρ : _root_.Representation K G W)
    (L : Subrepresentation (_root_.Representation.restrictScalars R ρ)) (a : R[G])
    (x : L.toSubmodule) :
    ((L.toRepresentation.asAlgebraHom a x : L.toSubmodule) : W) =
      ρ.asAlgebraHom (MonoidAlgebra.mapRingHom G (algebraMap R K) a) x.val := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single g c =>
    rw [_root_.Representation.asAlgebraHom_single, MonoidAlgebra.mapRingHom_single,
      _root_.Representation.asAlgebraHom_single, LinearMap.smul_apply, LinearMap.smul_apply,
      Submodule.coe_smul_of_tower, algebraMap_smul]
    congr 1
    simp [Subrepresentation.toRepresentation_apply, _root_.Representation.restrictScalars_apply]

omit [IsDomain R] [IsDiscreteValuationRing R] [HenselianRing R (IsLocalRing.maximalIdeal R)]
  [Field K] [Algebra R K] [IsFractionRing R K] [Finite G] in
private theorem asAlgebraHom_baseChange_mapRingHom {L : Type u} [AddCommGroup L] [Module R L]
    (ρL : _root_.Representation R G L) (a : R[G]) :
    (_root_.Representation.baseChange F ρL).asAlgebraHom
      (MonoidAlgebra.mapRingHom G (algebraMap R F) a) =
      (ρL.asAlgebraHom a).baseChange F := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, map_add, LinearMap.baseChange_add, hu, hv]
  | single g c =>
    ext z; simp [MonoidAlgebra.mapRingHom_single, _root_.Representation.asAlgebraHom_single]

/-- **Block Orthogonality of the Brauer Decomposition Matrix**: for `b ≠ b'` block idempotents of
`F[G]`, if `V r` belongs to `b̂_K` and `S i` belongs to `b'`, then the entry `(r, i)` is `0`. -/
theorem decompositionMatrix_eq_zero_of_belongsToBlock {J I : Type*}
    (V : J → FGModuleCat.{u} K[G]) (S : I → FGModuleCat.{u} F[G])
    [∀ i, IsSimpleModule F[G] (S i)] (hπ_surj : Function.Surjective (algebraMap R F))
    (hπ_ker : RingHom.ker (algebraMap R F) = IsLocalRing.maximalIdeal R)
    {b b' : F[G]} (hb : Ring.IsBlockIdempotent b) (hb' : Ring.IsBlockIdempotent b') (hne : b ≠ b')
    {r : J} {i : I}
    (hVr : MonoidAlgebra.BelongsToBlock
      (MonoidAlgebra.mapRingHom G (algebraMap R K)
        (MonoidAlgebra.centralLift hπ_surj hπ_ker hb.mem_centralIdempotents)) (V r))
    (hSi : MonoidAlgebra.BelongsToBlock b' (S i)) :
    decompositionMatrix V S hπ_surj hπ_ker r i = 0 := by
  let _ := Fintype.ofFinite G
  have : Module.Finite K K[G] := .of_basis (MonoidAlgebra.basis G K)
  have : IsArtinianRing F[G] := IsArtinianRing.of_finite F F[G]
  rw [decompositionMatrix_apply]
  let W := (V r).obj
  let _ := Module.restrictScalars K K[G] W; have := IsScalarTower.restrictScalars K K[G] W
  have : Module.Finite K[G] W := (V r).property; have : FiniteDimensional K W :=
      Module.Finite.trans K[G] W
  let ρ := _root_.Representation.ofModule' (k := K) (G := G) W
  have : Module.Finite K[G] ρ.asModule :=
    Module.Finite.of_restrictScalars_finite K K[G] ρ.asModule
  let eW0 : _root_.Representation.asModule ρ ≃ₗ[K[G]] W := Representation.ofModule'AsModuleEquiv W
  let _ : Module R W := Module.compHom W (algebraMap R K)
  have : IsScalarTower R K W := IsScalarTower.of_compHom R K W
  have : Module.IsTorsionFree R W := .trans_faithfulSMul R K W
  obtain ⟨L, -, hfin, -, ⟨eL⟩⟩ := exists_stableLattice_of_finiteDimensional (R := R) ρ
  have : Module.Finite R L.toSubmodule := hfin
  have : Module.Finite F[G] (_root_.Representation.baseChange F L.toRepresentation).asModule :=
    Module.Finite.of_restrictScalars_finite F F[G] _
  have hVeq : (ExactK0.of (V r) : ExactK0 (finiteModulesExactStructure K[G])) =
      ExactK0.of (asModuleFG ρ) :=
    (ExactK0.of_congr (LinearEquiv.toFGModuleCatIso eW0)).symm
  rw [hVeq, decompositionMapK0_of_lattice hπ_surj hπ_ker ρ L.toRepresentation eL,
    jordanHolderCoordinate_of]
  set bLift := MonoidAlgebra.centralLift hπ_surj hπ_ker hb.mem_centralIdempotents
  set eK := MonoidAlgebra.mapRingHom G (algebraMap R K) bLift
  have hρ_b : ρ.asAlgebraHom eK = 1 :=
    (MonoidAlgebra.belongsToBlock_asModule_iff ρ eK).mp <| MonoidAlgebra.belongsToBlock_iff.mpr
      fun x ↦ eW0.injective (by rw [eW0.map_smul, MonoidAlgebra.belongsToBlock_iff.mp hVr (eW0 x)])
  have hL_b : L.toRepresentation.asAlgebraHom bLift = 1 := LinearMap.ext fun x ↦ Subtype.ext <| by
    rw [asAlgebraHom_subrepresentation_apply, hρ_b, Module.End.one_eq_id, LinearMap.id_apply,
      Module.End.one_eq_id, LinearMap.id_apply]
  have hF_b : MonoidAlgebra.BelongsToBlock b
      (_root_.Representation.baseChange F L.toRepresentation).asModule := by
    rw [MonoidAlgebra.belongsToBlock_asModule_iff,
      ← MonoidAlgebra.mapRingHom_centralLift hπ_surj hπ_ker hb.mem_centralIdempotents,
      asAlgebraHom_baseChange_mapRingHom, hL_b, Module.End.one_eq_id, LinearMap.baseChange_id,
      Module.End.one_eq_id]
  exact mod_cast MonoidAlgebra.jordanHolderMultiplicity_eq_zero_of_isBlockIdempotent_ne
    hb hb' hne hF_b hSi

end DecompositionOrthogonality

end TauCeti

/-! ### 3. Ordinary Block Kernels and the Michler–Navarro Characterization -/

namespace MonoidAlgebra

section LeftMulStabilizer

variable {A B G : Type*} [Semiring A] [Semiring B] [Group G]

/-- The subgroup `{g : G | single g 1 * x = x}` stabilizing `x : A[G]` under left multiplication. -/
def leftMulStabilizer (x : A[G]) : Subgroup G where
  carrier := {g : G | single g (1 : A) * x = x}
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change single (g₁ * g₂) (1 : A) * x = x
    rw [← one_mul (1 : A), ← single_mul_single, mul_assoc, h₂, h₁]
  one_mem' := by change single 1 (1 : A) * x = x; rw [← one_def, one_mul]
  inv_mem' {g} hg := by
    change single g⁻¹ (1 : A) * x = x
    calc single g⁻¹ (1 : A) * x = (single g⁻¹ (1 : A) * single g (1 : A)) * x := by
          rw [mul_assoc, hg]
      _ = x := by rw [single_mul_single, inv_mul_cancel, one_mul, ← one_def, one_mul]

theorem leftMulStabilizer_def (x : A[G]) :
    (leftMulStabilizer x : Set G) = {g : G | single g (1 : A) * x = x} := (rfl)

@[simp, grind =]
theorem mem_leftMulStabilizer_iff {x : A[G]} {g : G} :
    g ∈ leftMulStabilizer x ↔ single g (1 : A) * x = x := Iff.rfl

@[simp, grind =]
theorem leftMulStabilizer_zero : leftMulStabilizer (0 : A[G]) = ⊤ := by
  rw [eq_top_iff]; rintro g -; exact mul_zero (single g (1 : A))

/-- An injective ring homomorphism `f : A →+* B` preserves `leftMulStabilizer` exactly. -/
theorem leftMulStabilizer_mapRingHom_of_injective {f : A →+* B} (hf : Function.Injective f)
    (x : A[G]) : leftMulStabilizer (mapRingHom G f x) = leftMulStabilizer x := by
  refine le_antisymm (fun g hg ↦ ?_) fun g hg ↦ ?_
  · apply mapRingHom_injective_of hf
    rw [map_mul, mapRingHom_single, map_one]; exact mem_leftMulStabilizer_iff.mp hg
  · change single g (1 : B) * mapRingHom G f x = mapRingHom G f x
    rw [← map_one f, ← mapRingHom_single, ← map_mul, mem_leftMulStabilizer_iff.mp hg]

/-- For a central element `x ∈ Subring.center R[G]`, `leftMulStabilizer x` is normal in `G`. -/
theorem leftMulStabilizer_normal_of_mem_center {R : Type*} [Ring R] {x : R[G]}
    (hx : x ∈ Subring.center R[G]) : (leftMulStabilizer x).Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  rw [mem_leftMulStabilizer_iff] at hn ⊢
  have hfactor : single (g * n * g⁻¹) (1 : R) =
      single g (1 : R) * single n (1 : R) * single g⁻¹ (1 : R) := by
    rw [single_mul_single, single_mul_single, one_mul, one_mul]
  calc single (g * n * g⁻¹) (1 : R) * x
    _ = single g (1 : R) * (single n (1 : R) * (single g⁻¹ (1 : R) * x)) := by
        rw [hfactor, mul_assoc, mul_assoc]
    _ = single g (1 : R) * ((single n (1 : R) * x) * single g⁻¹ (1 : R)) := by
        rw [Subring.mem_center_iff.mp hx (single g⁻¹ (1 : R)), mul_assoc (single n 1)]
    _ = (single g (1 : R) * x) * single g⁻¹ (1 : R) := by rw [hn, mul_assoc]
    _ = x * (single g (1 : R) * single g⁻¹ (1 : R)) := by
        rw [Subring.mem_center_iff.mp hx (single g (1 : R)), mul_assoc]
    _ = x := by rw [single_mul_single, mul_inv_cancel, one_mul, ← one_def, mul_one]

end LeftMulStabilizer

section SplitIntersection

variable {K : Type u} {G : Type v} [Field K] [Group G] [Fintype G]

omit [Fintype G] in
private theorem coeff_single_mul_one {A : Type*} [Semiring A] (g x : G) (y : A[G]) :
    (single g (1 : A) * y).coeff x = y.coeff (g⁻¹ * x) := by
  classical
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [mul_add, coeff_add, FunLike.coe_add, Pi.add_apply, hu, hv]
  | single h c =>
    rw [single_mul_single, one_mul, coeff_single, coeff_single, Finsupp.single_apply,
      Finsupp.single_apply, inv_mul_eq_iff_eq_mul]

private theorem single_mul_primitiveCentralIdempotent_eq_of_mem_ker {V : Type w} [AddCommGroup V]
    [Module K V] (σ : Representation K G V) {g : G} (hg : g ∈ σ.ker) :
    single g (1 : K) * TauCeti.Representation.primitiveCentralIdempotent σ =
      TauCeti.Representation.primitiveCentralIdempotent σ := by
  ext x
  rw [coeff_single_mul_one, TauCeti.Representation.primitiveCentralIdempotent_coeff,
    TauCeti.Representation.primitiveCentralIdempotent_coeff, mul_inv_rev, inv_inv]
  have hchar : σ.character (x⁻¹ * g) = σ.character x⁻¹ := by
    simp only [Representation.character, map_mul, MonoidHom.mem_ker.mp hg, mul_one]
  rw [hchar]

end SplitIntersection

section SplitIntersectionFinite

variable {K : Type u} {G : Type v} [Field K] [Group G] [Finite G]
  {J : Type*} [Finite J] {U : J → Type w} [∀ r, AddCommGroup (U r)] [∀ r, Module K (U r)]
  (ρ : ∀ r, Representation K G (U r)) [∀ r, (ρ r).IsIrreducible] [Algebra.IsSchurSplit K K[G]]

/-- Over Schur-split `K[G]` (`IsUnit (Nat.card G : K)`), `leftMulStabilizer e` equals
`⨅ r, (ρ r).ker` over the irreducible representations belonging to `e`. -/
theorem leftMulStabilizer_eq_iInf_ker (hG : IsUnit (Nat.card G : K))
    (hind : Pairwise fun r s ↦ IsEmpty ((ρ r).Equiv (ρ s)))
    (hexh : ∀ {W : Type u} [AddCommGroup W] [Module K W] (σ : Representation K G W),
      σ.IsIrreducible → ∃ r, Nonempty (σ.Equiv (ρ r)))
    {e : K[G]} (he : e ∈ TauCeti.centralIdempotents K[G]) :
    leftMulStabilizer e =
      ⨅ r : {r : J // BelongsToBlock e (ρ r).asModule}, (ρ r.val).ker := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite J
  ext g; rw [mem_leftMulStabilizer_iff, Subgroup.mem_iInf]
  refine ⟨fun hg ⟨r, hr⟩ ↦ ?_, fun hg ↦ ?_⟩
  · rw [MonoidHom.mem_ker]
    have hr1 : (ρ r).asAlgebraHom e = 1 := (belongsToBlock_asModule_iff (ρ r) e).mp hr
    have h := congrArg (ρ r).asAlgebraHom hg
    rwa [map_mul, hr1, mul_one, Representation.asAlgebraHom_single_one] at h
  · conv_lhs => rw [eq_sum_primitiveCentralIdempotent_filter_belongsToBlock ρ hG hind hexh he]
    conv_rhs => rw [eq_sum_primitiveCentralIdempotent_filter_belongsToBlock ρ hG hind hexh he]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r hr ↦
      single_mul_primitiveCentralIdempotent_eq_of_mem_ker (ρ r)
        (hg ⟨r, (Finset.mem_filter.mp hr).2⟩)

end SplitIntersectionFinite

section OrdinaryBlockKernelDef

variable {R F G : Type*} [CommRing R] [CommRing F] [Algebra R F] [Group G] [Finite G]
  {I : Ideal R} [HenselianRing R I]
  (hπ : Function.Surjective (algebraMap R F)) (hI : RingHom.ker (algebraMap R F) = I)

/-- The **ordinary block kernel** $\mathrm{Ker}(B) \le G$ of `b : F[G]` with respect to a Henselian
reduction `algebraMap R F` of kernel `I`: `leftMulStabilizer (centralLift hπ hI hb)` in `R[G]` when
`b ∈ TauCeti.centralIdempotents F[G]`, and `⊥` otherwise. -/
noncomputable def ordinaryBlockKernel (b : F[G]) : Subgroup G := by
  classical
  exact if hb : b ∈ TauCeti.centralIdempotents F[G] then
    leftMulStabilizer (centralLift hπ hI hb) else ⊥

theorem ordinaryBlockKernel_def (b : F[G]) :
    ordinaryBlockKernel hπ hI b = by
      classical
      exact if hb : b ∈ TauCeti.centralIdempotents F[G] then
        leftMulStabilizer (centralLift hπ hI hb) else ⊥ := (rfl)

/-- For `hb : b ∈ TauCeti.centralIdempotents F[G]`, `ordinaryBlockKernel hπ hI b` equals
`leftMulStabilizer (centralLift hπ hI hb)`. -/
theorem ordinaryBlockKernel_eq_leftMulStabilizer {b : F[G]}
    (hb : b ∈ TauCeti.centralIdempotents F[G]) :
    ordinaryBlockKernel hπ hI b = leftMulStabilizer (centralLift hπ hI hb) := by
  classical rw [ordinaryBlockKernel_def, dite_eq_left hb]

/-- Guard lemma: when `b ∉ TauCeti.centralIdempotents F[G]`, `ordinaryBlockKernel hπ hI b = ⊥`. -/
theorem ordinaryBlockKernel_eq_bot_of_notMem {b : F[G]}
    (hb : b ∉ TauCeti.centralIdempotents F[G]) :
    ordinaryBlockKernel hπ hI b = ⊥ := by
  classical rw [ordinaryBlockKernel_def, dite_eq_right hb]

/-- `ordinaryBlockKernel hπ hI b` is a normal subgroup of `G` for every `b : F[G]`. -/
instance instNormalOrdinaryBlockKernel (b : F[G]) : (ordinaryBlockKernel hπ hI b).Normal := by
  classical
  by_cases hb : b ∈ TauCeti.centralIdempotents F[G]
  · rw [ordinaryBlockKernel_eq_leftMulStabilizer hπ hI hb]
    exact leftMulStabilizer_normal_of_mem_center
      (TauCeti.mem_centralIdempotents.mp (centralLift_mem_centralIdempotents hπ hI hb)).2
  · rw [ordinaryBlockKernel_eq_bot_of_notMem hπ hI hb]; infer_instance

/-- **Stabilizer characterization in `R[G]`**: for `hb : b ∈ TauCeti.centralIdempotents F[G]`,
`g ∈ ordinaryBlockKernel hπ hI b` iff `single g 1 * centralLift hπ hI hb = centralLift hπ hI hb`. -/
@[simp, grind =]
theorem mem_ordinaryBlockKernel_iff {b : F[G]} (hb : b ∈ TauCeti.centralIdempotents F[G]) {g : G} :
    g ∈ ordinaryBlockKernel hπ hI b ↔
      single g (1 : R) * centralLift hπ hI hb = centralLift hπ hI hb := by
  rw [ordinaryBlockKernel_eq_leftMulStabilizer hπ hI hb, mem_leftMulStabilizer_iff]

/-- **Stabilizer characterization in `K[G]`**: when `algebraMap R K` is injective, membership in
`ordinaryBlockKernel hπ hI b` is equivalent to fixing the embedded Henselian lift in `K[G]`. -/
theorem mem_ordinaryBlockKernel_iff_mapRingHom {K : Type*} [Semiring K] [Algebra R K]
    (hK : Function.Injective (algebraMap R K)) {b : F[G]}
    (hb : b ∈ TauCeti.centralIdempotents F[G]) {g : G} :
    g ∈ ordinaryBlockKernel hπ hI b ↔
      single g (1 : K) * mapRingHom G (algebraMap R K) (centralLift hπ hI hb) =
        mapRingHom G (algebraMap R K) (centralLift hπ hI hb) := by
  rw [ordinaryBlockKernel_eq_leftMulStabilizer hπ hI hb,
    ← leftMulStabilizer_mapRingHom_of_injective hK, mem_leftMulStabilizer_iff]

/-- **Modular reduction consequence**: every `g ∈ ordinaryBlockKernel hπ hI b` fixes `b` under left
multiplication in `F[G]` (`single g 1 * b = b`). -/
theorem single_mul_eq_of_mem_ordinaryBlockKernel {b : F[G]}
    (hb : b ∈ TauCeti.centralIdempotents F[G]) {g : G} (hg : g ∈ ordinaryBlockKernel hπ hI b) :
    single g (1 : F) * b = b := by
  simpa only [map_mul, mapRingHom_single, map_one, mapRingHom_centralLift] using
    congrArg (mapRingHom G (algebraMap R F)) ((mem_ordinaryBlockKernel_iff hπ hI hb).mp hg)

end OrdinaryBlockKernelDef

section OrdinaryBlockKernelIntersection

variable {R F : Type*} {K : Type u} {G : Type v} [CommRing R] [CommRing F] [Algebra R F]
  [Field K] [Algebra R K] [Group G] [Finite G] {I : Ideal R} [HenselianRing R I]
  (hπ : Function.Surjective (algebraMap R F)) (hI : RingHom.ker (algebraMap R F) = I)
  {J : Type*} [Finite J] {U : J → Type w} [∀ r, AddCommGroup (U r)] [∀ r, Module K (U r)]
  (ρ : ∀ r, Representation K G (U r)) [∀ r, (ρ r).IsIrreducible] [Algebra.IsSchurSplit K K[G]]

/-- **Ordinary Block Kernel as Intersection of Character Kernels**: over Schur-split `K[G]` with
`IsUnit (Nat.card G : K)` and `Function.Injective (algebraMap R K)`, `ordinaryBlockKernel hπ hI b`
equals `⨅ r : {r : J // BelongsToBlock b̂_K (ρ r).asModule}, (ρ r).ker`
($\bigcap_{\chi \in \mathrm{Irr}(B)} \ker(\chi)$). -/
theorem ordinaryBlockKernel_eq_iInf_ker (hK : Function.Injective (algebraMap R K)) {b : F[G]}
    (hb : b ∈ TauCeti.centralIdempotents F[G]) (hG : IsUnit (Nat.card G : K))
    (hind : Pairwise fun r s ↦ IsEmpty ((ρ r).Equiv (ρ s)))
    (hexh : ∀ {W : Type u} [AddCommGroup W] [Module K W] (σ : Representation K G W),
      σ.IsIrreducible → ∃ r, Nonempty (σ.Equiv (ρ r))) :
    ordinaryBlockKernel hπ hI b =
      ⨅ r : {r : J // BelongsToBlock
          (mapRingHom G (algebraMap R K) (centralLift hπ hI hb)) (ρ r).asModule},
        (ρ r.val).ker := by
  rw [ordinaryBlockKernel_eq_leftMulStabilizer hπ hI hb,
    ← leftMulStabilizer_mapRingHom_of_injective hK,
    leftMulStabilizer_eq_iInf_ker ρ hG hind hexh
      (mapRingHom_mem_centralIdempotents_of (algebraMap R K)
        (centralLift_mem_centralIdempotents hπ hI hb))]

/-- Characteristic-zero specialization of `ordinaryBlockKernel_eq_iInf_ker`. -/
theorem ordinaryBlockKernel_eq_iInf_ker_of_charZero (hK : Function.Injective (algebraMap R K))
    {b : F[G]} (hb : b ∈ TauCeti.centralIdempotents F[G]) [CharZero K]
    (hind : Pairwise fun r s ↦ IsEmpty ((ρ r).Equiv (ρ s)))
    (hexh : ∀ {W : Type u} [AddCommGroup W] [Module K W] (σ : Representation K G W),
      σ.IsIrreducible → ∃ r, Nonempty (σ.Equiv (ρ r))) :
    ordinaryBlockKernel hπ hI b =
      ⨅ r : {r : J // BelongsToBlock
          (mapRingHom G (algebraMap R K) (centralLift hπ hI hb)) (ρ r).asModule},
        (ρ r.val).ker :=
  ordinaryBlockKernel_eq_iInf_ker hπ hI ρ hK hb
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit hind hexh

end OrdinaryBlockKernelIntersection

section MichlerNavarro

variable {R F G : Type*} {p : ℕ} [CommRing R] [Field F] [CharP F p] [Algebra R F]
  [Group G] [Finite G] {I : Ideal R} [HenselianRing R I]
  (hπ : Function.Surjective (algebraMap R F)) (hI : RingHom.ker (algebraMap R F) = I)

omit [CharP F p] [Algebra R F] [Finite G] [HenselianRing R I] in
private theorem coeff_mul_single_unit {A : Type*} [Semiring A] (z x : G) (y : A[G]) :
    (y * single z (1 : A)).coeff (x * z) = y.coeff x := by
  classical
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [add_mul, coeff_add, FunLike.coe_add, Pi.add_apply, hu, hv]
  | single h c =>
    rw [single_mul_single, mul_one, coeff_single, coeff_single, Finsupp.single_apply,
      Finsupp.single_apply, mul_left_inj z]

/-- For any block idempotent `b : F[G]` (`CharP F p`, `p.Prime`), `p` does not divide
`Nat.card (ordinaryBlockKernel hπ hI b)`. -/
theorem not_dvd_card_ordinaryBlockKernel (hp : p.Prime) {b : F[G]} (hb : Ring.IsBlockIdempotent b) :
    ¬ p ∣ Nat.card (ordinaryBlockKernel hπ hI b) := by
  intro hdvd
  let _ := Fintype.ofFinite G; have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u₀, hu₀⟩ := exists_prime_orderOf_dvd_card' p hdvd
  let U : Subgroup G := Subgroup.zpowers u₀.val
  have hUN : U ≤ ordinaryBlockKernel hπ hI b := Subgroup.zpowers_le.mpr u₀.property
  let _ := Fintype.ofFinite U; let _ := Fintype.ofFinite (G ⧸ U)
  have hcardU : Fintype.card U = p := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, Subgroup.orderOf_coe, hu₀]
  have hmul_left : ∀ x : U, single (x : G) (1 : F) * b = b := fun x ↦
    single_mul_eq_of_mem_ordinaryBlockKernel hπ hI hb.mem_centralIdempotents (hUN x.property)
  have hmul_right : ∀ x : U, b * single (x : G) (1 : F) = b := fun x ↦
    (TauCeti.mul_comm_of_mem_centralIdempotents hb.mem_centralIdempotents
      (single (x : G) (1 : F))).trans (hmul_left x)
  have hcoeff : ∀ (q : G ⧸ U) (x : U),
      b.coeff (Quotient.out q * (x : G)) = b.coeff (Quotient.out q) := fun q x ↦ by
    have hc := coeff_mul_single_unit ((x : G)⁻¹) (Quotient.out q * (x : G)) b
    rw [mul_inv_cancel_right, ← Subgroup.coe_inv, hmul_right x⁻¹] at hc; exact hc.symm
  let equiv : (G ⧸ U) × U ≃ G :=
    { toFun := fun qx ↦ Quotient.out qx.1 * (qx.2 : G)
      invFun := fun g ↦ (QuotientGroup.mk g, ⟨(Quotient.out (QuotientGroup.mk g : G ⧸ U))⁻¹ * g,
        QuotientGroup.leftRel_apply.mp (Quotient.exact (Quotient.out_eq _))⟩)
      left_inv := fun ⟨q, x⟩ ↦ by
        have hq : (QuotientGroup.mk (Quotient.out q * (x : G)) : G ⧸ U) = q :=
          (QuotientGroup.eq.mpr <| by
            rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]; exact inv_mem x.property).trans
            (Quotient.out_eq q)
        ext; · exact hq
        · dsimp only; rw [hq, inv_mul_cancel_left]
      right_inv := fun g ↦ mul_inv_cancel_left _ g }
  let t : F[G] := ∑ q : G ⧸ U, single (Quotient.out q) (b.coeff (Quotient.out q))
  let sU : F[G] := ∑ x : U, single (x : G) (1 : F)
  have hsU_b : sU * b = 0 := by
    change (∑ x : U, single (x : G) (1 : F)) * b = 0
    rw [Finset.sum_mul, Finset.sum_congr rfl fun x _ ↦ hmul_left x, Finset.sum_const,
      Finset.card_univ, hcardU, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul]
  have htsU : t * sU = b := by
    have h1 : t * sU = ∑ qx : (G ⧸ U) × U, single (equiv qx) (b.coeff (equiv qx)) := by
      dsimp only [t, sU, equiv]; rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun ⟨q, x⟩ _ ↦ ?_
      dsimp only; rw [single_mul_single, mul_one, ← hcoeff q x]; rfl
    rw [h1, Equiv.sum_comp equiv fun g ↦ single g (b.coeff g)]; ext g; simp [coeff_single]
  exact hb.ne_zero <| by
    calc b = (t * sU) * b := by rw [htsU, hb.isIdempotentElem.eq]
      _ = 0 := by rw [mul_assoc, hsU_b, mul_zero]

/-- **Normal $p'$-Subgroup Property of Ordinary Block Kernels**: for every block idempotent `b` of
`F[G]` (`CharP F p`, `p.Prime`), `ordinaryBlockKernel hπ hI b` is a `{p}ᶜ`-group ($p'$-group). -/
theorem isPiGroup_ordinaryBlockKernel (hp : p.Prime) {b : F[G]} (hb : Ring.IsBlockIdempotent b) :
    IsPiGroup ({p}ᶜ : Set ℕ) (ordinaryBlockKernel hπ hI b) := by
  rw [isPiGroup_iff_prime_dvd_card]; intro q _ hdvd hqp
  exact not_dvd_card_ordinaryBlockKernel hπ hI hp hb ((by simpa using hqp : q = p) ▸ hdvd)

/-- The order of `ordinaryBlockKernel hπ hI b` is coprime to `p` for every block idempotent `b`. -/
theorem coprime_card_ordinaryBlockKernel (hp : p.Prime) {b : F[G]} (hb : Ring.IsBlockIdempotent b) :
    Nat.Coprime p (Nat.card (ordinaryBlockKernel hπ hI b)) :=
  hp.coprime_iff_not_dvd.mpr (not_dvd_card_ordinaryBlockKernel hπ hI hp hb)

/-- Every ordinary block kernel `ordinaryBlockKernel hπ hI b` of a block idempotent `b` is contained
in $O_{p'}(G)$ (`Subgroup.piCore ({p}ᶜ : Set ℕ) G`). -/
theorem ordinaryBlockKernel_le_piCore (hp : p.Prime) {b : F[G]} (hb : Ring.IsBlockIdempotent b) :
    ordinaryBlockKernel hπ hI b ≤ Subgroup.piCore ({p}ᶜ : Set ℕ) G :=
  Subgroup.le_piCore_of_isPiGroup (isPiGroup_ordinaryBlockKernel hπ hI hp hb)

include hπ hI in
omit [CharP F p] [Group G] [Finite G] in
private theorem isUnit_of_map_surjective_henselian {a : R} (ha : algebraMap R F a ≠ 0) :
    IsUnit a := by
  obtain ⟨r, hr⟩ := hπ (algebraMap R F a)⁻¹
  have hmem : 1 - a * r ∈ I := by
    rw [← hI, RingHom.mem_ker, map_sub, map_one, map_mul, hr, mul_inv_cancel₀ ha, sub_self]
  have hu := Ring.mem_jacobson_iff.mp (HenselianRing.jac hmem) (-1)
  have heq : (1 - a * r) * (-1) + 1 = a * r := by ring
  exact isUnit_of_mul_isUnit_left (heq ▸ hu)

/-- **Michler--Navarro Theorem (general nontrivial representation form)**: for any block idempotent
`b` of `F[G]` (`CharP F p`, `p.Prime`) and any nontrivial `K[G]`-representation `ρ₀` belonging to
the lifted block idempotent, `ordinaryBlockKernel hπ hI b` equals $O_{p'}(\ker(\rho_0))$. -/
theorem ordinaryBlockKernel_eq_map_piCore_ker_of_nontrivial {K V₀ : Type*} [CommSemiring K]
    [Algebra R K] [AddCommMonoid V₀] [Module K V₀] [Nontrivial V₀] (hp : p.Prime)
    {b : F[G]} (hb : Ring.IsBlockIdempotent b) (ρ₀ : Representation K G V₀)
    (hρ₀ : BelongsToBlock
      (mapRingHom G (algebraMap R K) (centralLift hπ hI hb.mem_centralIdempotents)) ρ₀.asModule) :
    ordinaryBlockKernel hπ hI b =
      (Subgroup.piCore ({p}ᶜ : Set ℕ) ρ₀.ker).map ρ₀.ker.subtype := by
  let _ := Fintype.ofFinite G
  set N := ordinaryBlockKernel hπ hI b
  have hρ₀_alg : ρ₀.asAlgebraHom
      (mapRingHom G (algebraMap R K) (centralLift hπ hI hb.mem_centralIdempotents)) = 1 :=
    (belongsToBlock_asModule_iff ρ₀ _).mp hρ₀
  have hN_le_ker : N ≤ ρ₀.ker := fun g hg ↦ by
    rw [MonoidHom.mem_ker]
    have hK := congrArg (fun z ↦ ρ₀.asAlgebraHom (mapRingHom G (algebraMap R K) z))
      ((mem_ordinaryBlockKernel_iff hπ hI hb.mem_centralIdempotents).mp hg)
    simpa only [map_mul, mapRingHom_single, map_one, Representation.asAlgebraHom_single_one,
      hρ₀_alg, mul_one] using hK
  have hle : N ≤ (Subgroup.piCore ({p}ᶜ : Set ℕ) ρ₀.ker).map ρ₀.ker.subtype := by
    have hN_pi : IsPiGroup ({p}ᶜ : Set ℕ) (N.subgroupOf ρ₀.ker) :=
      (isPiGroup_ordinaryBlockKernel hπ hI hp hb).of_equiv (N.subgroupOfEquivOfLe hN_le_ker).symm
    simpa only [Subgroup.map_subgroupOf_eq_of_le hN_le_ker] using
      Subgroup.map_mono (f := ρ₀.ker.subtype) (Subgroup.le_piCore_of_isPiGroup hN_pi)
  refine le_antisymm hle ?_
  set M := (Subgroup.piCore ({p}ᶜ : Set ℕ) ρ₀.ker).map ρ₀.ker.subtype
  have : ρ₀.ker.Normal := ρ₀.normal_ker
  have hM_norm : M.Normal := ConjAct.normal_of_characteristic_of_normal
  let _ := Fintype.ofFinite M
  have hM_pi : IsPiGroup ({p}ᶜ : Set ℕ) M :=
    (Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) ρ₀.ker).map ρ₀.ker.subtype
  have hM_not_dvd : ¬ p ∣ Nat.card M := fun hdvd ↦
    ((isPiGroup_iff_prime_dvd_card.mp hM_pi) p hp hdvd) rfl
  have hcardF_ne : algebraMap R F (Nat.card M : R) ≠ 0 := by
    rw [map_natCast]; exact fun h0 ↦ hM_not_dvd ((CharP.cast_eq_zero_iff F p (Nat.card M)).mp h0)
  obtain ⟨uM, huM⟩ := isUnit_of_map_surjective_henselian hπ hI hcardF_ne
  let sM : R[G] := ∑ m : M, single (m : G) (1 : R)
  let eM : R[G] := ((uM⁻¹ : Rˣ) : R) • sM
  have hsingle_sM : ∀ m₀ : M, single (m₀ : G) (1 : R) * sM = sM := fun m₀ ↦ by
    dsimp only [sM]; rw [Finset.mul_sum]
    have h1 : ∀ m : M, single (m₀ : G) (1 : R) * single (m : G) (1 : R) =
        single ((m₀ * m : M) : G) (1 : R) := fun m ↦ by rw [single_mul_single, one_mul]; rfl
    simp_rw [h1]; exact Equiv.sum_comp (Equiv.mulLeft m₀) fun m ↦ single (m : G) (1 : R)
  have hsingle_eM : ∀ m₀ : M, single (m₀ : G) (1 : R) * eM = eM := fun m₀ ↦ by
    dsimp only [eM]; rw [Algebra.mul_smul_comm, hsingle_sM m₀]
  have huM_card : ((uM⁻¹ : Rˣ) : R) * (Nat.card M : R) = 1 := by rw [← huM]; exact uM.inv_mul
  have heM_idem : IsIdempotentElem eM := by
    change (((uM⁻¹ : Rˣ) : R) • sM) * eM = eM; rw [Algebra.smul_mul_assoc]
    have hsM_eM : sM * eM = (Fintype.card M) • eM := by
      dsimp only [sM]; rw [Finset.sum_mul, Finset.sum_congr rfl fun m _ ↦ hsingle_eM m,
        Finset.sum_const, Finset.card_univ]
    rw [hsM_eM, ← Nat.cast_smul_eq_nsmul R, ← Nat.card_eq_fintype_card, smul_smul, huM_card,
      one_smul]
  have heM_cent : eM ∈ TauCeti.centralIdempotents R[G] := by
    refine TauCeti.mem_centralIdempotents.mpr ⟨heM_idem, Subring.mem_center_iff.mpr fun x ↦ ?_⟩
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => rw [add_mul, mul_add, hu, hv]
    | single g c =>
      dsimp only [eM, sM]; rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; congr 1
      rw [Finset.mul_sum, Finset.sum_mul]; simp only [single_mul_single, mul_one, one_mul]
      let conjM : M ≃ M :=
        { toFun := fun m ↦ ⟨g * m.val * g⁻¹, hM_norm.conj_mem m.val m.property g⟩
          invFun := fun m ↦ ⟨g⁻¹ * m.val * g, by
            simpa only [inv_inv] using hM_norm.conj_mem m.val m.property g⁻¹⟩
          left_inv := fun m ↦ Subtype.ext <| by group
          right_inv := fun m ↦ Subtype.ext <| by group }
      exact (Finset.sum_congr rfl fun m _ ↦ by
        change single (g * m.val) c =
            single (g * m.val * g⁻¹ * g) c; rw [inv_mul_cancel_right]).trans
        (Equiv.sum_comp conjM fun m ↦ single ((m : G) * g) c)
  have hbLift_block :=
    (Ring.isBlockIdempotent_centralLift_iff hπ hI hb.mem_centralIdempotents).mpr hb
  have hM_le_ker : M ≤ ρ₀.ker := Subgroup.map_subtype_le _
  have hρ₀_eM : ρ₀.asAlgebraHom (mapRingHom G (algebraMap R K) eM) = 1 := by
    rw [show eM = algebraMap R R[G] ((uM⁻¹ : Rˣ) : R) * sM from Algebra.smul_def _ _,
      map_mul, map_mul]
    have hu_map : mapRingHom G (algebraMap R K) (algebraMap R R[G] ((uM⁻¹ : Rˣ) : R)) =
        algebraMap K K[G] (algebraMap R K ((uM⁻¹ : Rˣ) : R)) := by
      simp [Algebra.algebraMap_eq_smul_one, one_def]
    have hsM_map : ρ₀.asAlgebraHom (mapRingHom G (algebraMap R K) sM) = (Nat.card M : K) • 1 := by
      dsimp only [sM]; rw [map_sum, map_sum]
      have hterm : ∀ m : M,
          ρ₀.asAlgebraHom (mapRingHom G (algebraMap R K) (single (m : G) (1 : R))) = 1 := fun m ↦ by
        rw [mapRingHom_single, map_one, Representation.asAlgebraHom_single_one]
        exact MonoidHom.mem_ker.mp (hM_le_ker m.property)
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
    rw [hu_map, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, hsM_map, smul_mul_smul_comm,
      one_mul, ← map_natCast (algebraMap R K), ← map_mul, huM_card, map_one, one_smul]
  have heM_bLift : eM * centralLift hπ hI hb.mem_centralIdempotents =
      centralLift hπ hI hb.mem_centralIdempotents :=
    (hbLift_block.mul_eq_zero_or_eq heM_cent).resolve_left fun h0 ↦
      one_ne_zero (α := Module.End K V₀) <| by
        have h := congrArg (fun z ↦ ρ₀.asAlgebraHom (mapRingHom G (algebraMap R K) z)) h0
        rwa [map_mul, map_mul, hρ₀_eM, hρ₀_alg, mul_one, map_zero, map_zero] at h
  intro g hg
  rw [mem_ordinaryBlockKernel_iff hπ hI hb.mem_centralIdempotents, ← heM_bLift, ← mul_assoc,
    hsingle_eM ⟨g, hg⟩]

/-- **Michler--Navarro Characterization of Ordinary Block Kernels**: for every block idempotent
`b` of `F[G]` (`CharP F p`, `p.Prime`) and every irreducible `K[G]`-representation `ρ₀` belonging to
the lifted block idempotent, $\mathrm{Ker}(B) = O_{p'}(\ker(\rho_0))$. -/
theorem ordinaryBlockKernel_eq_map_piCore_ker {K V₀ : Type*} [Field K] [Algebra R K]
    [AddCommGroup V₀] [Module K V₀] (hp : p.Prime)
    {b : F[G]} (hb : Ring.IsBlockIdempotent b) (ρ₀ : Representation K G V₀) [ρ₀.IsIrreducible]
    (hρ₀ : BelongsToBlock
      (mapRingHom G (algebraMap R K) (centralLift hπ hI hb.mem_centralIdempotents)) ρ₀.asModule) :
    ordinaryBlockKernel hπ hI b =
      (Subgroup.piCore ({p}ᶜ : Set ℕ) ρ₀.ker).map ρ₀.ker.subtype := by
  have : Nontrivial V₀ := nontrivial_of_isIrreducible ρ₀
  exact ordinaryBlockKernel_eq_map_piCore_ker_of_nontrivial hπ hI hp hb ρ₀ hρ₀

/-- **Order characterization of `ordinaryBlockKernel`**: for any irreducible `ρ₀` in `B`, a normal
$p'$-subgroup `N` of `G` lies in `ordinaryBlockKernel hπ hI b` iff `N ≤ ρ₀.ker` (so
$\mathrm{Ker}(B)$ is the largest normal $p'$-subgroup of `G` contained in $\ker(\rho_0)$). -/
theorem le_ordinaryBlockKernel_iff_of_isPiGroup {K V₀ : Type*} [Field K] [Algebra R K]
    [AddCommGroup V₀] [Module K V₀] (hp : p.Prime) {b : F[G]} (hb : Ring.IsBlockIdempotent b)
    (ρ₀ : Representation K G V₀) [ρ₀.IsIrreducible]
    (hρ₀ : BelongsToBlock
      (mapRingHom G (algebraMap R K) (centralLift hπ hI hb.mem_centralIdempotents)) ρ₀.asModule)
    {N : Subgroup G} [N.Normal] (hN : IsPiGroup ({p}ᶜ : Set ℕ) N) :
    N ≤ ordinaryBlockKernel hπ hI b ↔ N ≤ ρ₀.ker := by
  rw [ordinaryBlockKernel_eq_map_piCore_ker hπ hI hp hb ρ₀ hρ₀]
  refine ⟨fun h ↦ h.trans (Subgroup.map_subtype_le _), fun h ↦ ?_⟩
  have hsub : N.subgroupOf ρ₀.ker ≤ Subgroup.piCore ({p}ᶜ : Set ℕ) ρ₀.ker :=
    Subgroup.le_piCore_of_isPiGroup (hN.of_equiv (N.subgroupOfEquivOfLe h).symm)
  simpa only [Subgroup.map_subgroupOf_eq_of_le h] using
    Subgroup.map_mono (f := ρ₀.ker.subtype) hsub

omit [CharP F p] in
/-- `(Representation.trivial K G K).asModule` belongs to the lifted principal block idempotent in
`K[G]`. -/
theorem belongsToBlock_mapRingHom_centralLift_principalBlockIdempotent_trivial
    {K : Type*} [CommSemiring K] [Algebra R K] :
    BelongsToBlock
      (mapRingHom G (algebraMap R K)
        (centralLift hπ hI (isBlockIdempotent_principalBlockIdempotent F G).mem_centralIdempotents))
      (Representation.trivial K G K).asModule := by
  rw [belongsToBlock_trivial_iff_augmentation_eq_one]
  have haug_map : ∀ x : R[G],
      MonoidAlgebra.augmentation K G (mapRingHom G (algebraMap R K) x) =
        algebraMap R K (MonoidAlgebra.augmentation R G x) := fun x ↦ by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => simp [hu, hv]
    | single g r => simp
  rw [haug_map, augmentation_centralLift_principalBlockIdempotent hπ hI, map_one]

/-- **Principal Block Kernel Equals $O_{p'}(G)$**: for `b₀ = principalBlockIdempotent F G` over a
field `F` of prime characteristic `p`, `ordinaryBlockKernel hπ hI b₀ = Subgroup.piCore {p}ᶜ G`. -/
@[simp, grind =]
theorem ordinaryBlockKernel_principalBlockIdempotent [Fact p.Prime] :
    ordinaryBlockKernel hπ hI (principalBlockIdempotent F G) =
      Subgroup.piCore ({p}ᶜ : Set ℕ) G := by
  have htriv := belongsToBlock_mapRingHom_centralLift_principalBlockIdempotent_trivial
    (G := G) (K := F) hπ hI
  rw [ordinaryBlockKernel_eq_map_piCore_ker_of_nontrivial hπ hI (Fact.out : p.Prime)
    (isBlockIdempotent_principalBlockIdempotent F G) (Representation.trivial F G F) htriv]
  have hker : (Representation.trivial F G F).ker = ⊤ := eq_top_iff.mpr fun g _ ↦ by
    rw [MonoidHom.mem_ker]; rfl
  rw [hker]; exact MulEquiv.map_piCore (Subgroup.topEquiv (G := G)) ({p}ᶜ : Set ℕ)

end MichlerNavarro

/-! ### 4. `[Nontrivial]` Separation Witnesses on `Multiplicative (ZMod 2)` -/

section Witnesses

private noncomputable def residueFieldPadicIntEquivZMod (p : ℕ) [Fact p.Prime] :
    IsLocalRing.ResidueField ℤ_[p] ≃+* ZMod p :=
  (Ideal.quotEquivOfEq (PadicInt.ker_toZMod (p := p)).symm).trans
    (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective (PadicInt.toZMod (p := p))))

private theorem charP_residueField_padicInt (p : ℕ) [Fact p.Prime] :
    CharP (IsLocalRing.ResidueField ℤ_[p]) p :=
  ⟨fun n ↦ by
    have eqv := residueFieldPadicIntEquivZMod p
    rw [← map_eq_zero_iff eqv eqv.injective, map_natCast, CharP.cast_eq_zero_iff (ZMod p) p n]⟩

private theorem zmod_two_mul_cases' (g : Multiplicative (ZMod 2)) :
    g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
  rcases Fin.exists_fin_two.mp ⟨Multiplicative.toAdd g, rfl⟩ with h0 | h1
  · exact Or.inl (Multiplicative.toAdd.injective h0)
  · exact Or.inr (Multiplicative.toAdd.injective h1)

private theorem isBlockIdempotent_of_mul_eq_smul {F G : Type*} [Field F] [CommGroup G] {e : F[G]}
    (he0 : e ≠ 0) (heid : IsIdempotentElem e) (hspan : ∀ x : F[G], ∃ r : F, x * e = r • e) :
    Ring.IsBlockIdempotent e := by
  refine ⟨TauCeti.mem_centralIdempotents.mpr
    ⟨heid, Subring.mem_center_iff.mpr fun x ↦ mul_comm x e⟩, he0, fun c₁ c₂ hc₁ _ hmul hsum ↦ ?_⟩
  obtain ⟨r, hr⟩ := hspan c₁
  have hc₁_eq : c₁ = r • e := by
    calc c₁ = c₁ * c₁ + c₁ * c₂ := by
          rw [hmul, add_zero, (TauCeti.isIdempotentElem_of_mem_centralIdempotents hc₁).eq]
      _ = r • e := by rw [← mul_add, hsum, hr]
  have hr_id : IsIdempotentElem r := by
    have hsq : (r * r) • e = r • e := by
      calc (r * r) • e = (r * r) • (e * e) := by rw [heid.eq]
        _ = (r • e) * (r • e) := (smul_mul_smul_comm r e r e).symm
        _ = r • e := by
          rw [← hc₁_eq, (TauCeti.isIdempotentElem_of_mem_centralIdempotents hc₁).eq, hc₁_eq]
    have hsub : (r * r - r) • e = 0 := by rw [sub_smul, hsq, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right he0)
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hr_id with rfl | rfl
  · exact Or.inl (by rw [hc₁_eq, zero_smul])
  · have hc₁_e : c₁ = e := hc₁_eq.trans (one_smul F e)
    exact Or.inr (add_left_cancel (a := e) (by rw [add_zero, ← hc₁_e, hsum, hc₁_e]))

/-- **`[Nontrivial]` modular-prime witness (`p = 2`)**: on `Multiplicative (ZMod 2)` over `ℤ_[2]`,
the ordinary block kernel of the principal block equals `⊥`. -/
theorem ordinaryBlockKernel_principal_padicInt_two_zmod_two_eq_bot :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      ordinaryBlockKernel (IsLocalRing.residue_surjective (R := ℤ_[2]))
        (IsLocalRing.ker_residue (R := ℤ_[2]))
        (principalBlockIdempotent (IsLocalRing.ResidueField ℤ_[2]) (Multiplicative (ZMod 2))) =
        ⊥ := by
  have : CharP (IsLocalRing.ResidueField ℤ_[2]) 2 := charP_residueField_padicInt 2
  refine ⟨⟨1, Multiplicative.ofAdd 1, by decide⟩,
    (ordinaryBlockKernel_principalBlockIdempotent (R := ℤ_[2])
      (F := IsLocalRing.ResidueField ℤ_[2]) (G := Multiplicative (ZMod 2))
      IsLocalRing.residue_surjective IsLocalRing.ker_residue).trans (eq_bot_iff.mpr fun g hg ↦ ?_)⟩
  rcases zmod_two_mul_cases' g with rfl | rfl
  · exact Subgroup.one_mem ⊥
  · exfalso
    have hpi := Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) (Multiplicative (ZMod 2))
    let x : Subgroup.piCore ({2}ᶜ : Set ℕ) (Multiplicative (ZMod 2)) :=
      ⟨Multiplicative.ofAdd 1, hg⟩
    have hord : orderOf (Multiplicative.ofAdd (1 : ZMod 2)) = 2 :=
      orderOf_eq_prime (by decide) (by decide)
    have hx_ord : orderOf x = 2 := (Subgroup.orderOf_coe x).symm.trans hord
    have hdvd : 2 ∣ orderOf x := dvd_of_eq hx_ord.symm
    exact hpi.mem_of_prime_dvd_orderOf Nat.prime_two hdvd rfl

/-- **`[Nontrivial]` coprime-prime principal witness (`p = 3`)**: on `Multiplicative (ZMod 2)` over
`ℤ_[3]`, the ordinary block kernel of the principal block equals `⊤`. -/
theorem ordinaryBlockKernel_principal_padicInt_three_zmod_two_eq_top :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      ordinaryBlockKernel (IsLocalRing.residue_surjective (R := ℤ_[3]))
        (IsLocalRing.ker_residue (R := ℤ_[3]))
        (principalBlockIdempotent (IsLocalRing.ResidueField ℤ_[3]) (Multiplicative (ZMod 2))) =
        ⊤ := by
  have : CharP (IsLocalRing.ResidueField ℤ_[3]) 3 := charP_residueField_padicInt 3
  refine ⟨⟨1, Multiplicative.ofAdd 1, by decide⟩,
    (ordinaryBlockKernel_principalBlockIdempotent (R := ℤ_[3])
      (F := IsLocalRing.ResidueField ℤ_[3]) (G := Multiplicative (ZMod 2))
      IsLocalRing.residue_surjective IsLocalRing.ker_residue).trans (eq_top_iff.mpr ?_)⟩
  have hpi : IsPiGroup ({3}ᶜ : Set ℕ) (⊤ : Subgroup (Multiplicative (ZMod 2))) := by
    rw [isPiGroup_iff_prime_dvd_card]
    have hcard : Nat.card (⊤ : Subgroup (Multiplicative (ZMod 2))) = 2 := by
      rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card]; decide
    rw [hcard]; intro q _ hdvd hq3
    rw [Set.mem_singleton_iff] at hq3; subst hq3; exact absurd hdvd (by decide)
  exact Subgroup.le_piCore_of_isPiGroup hpi

/-- **`[Nontrivial]` non-principal block witness (`p = 3`)**: on `Multiplicative (ZMod 2)` over
`ℤ_[3]`, `1 - b₀` is a block idempotent whose ordinary block kernel equals `⊥`, separating
`ordinaryBlockKernel` across distinct blocks of the same nontrivial group. -/
theorem ordinaryBlockKernel_nonprincipal_padicInt_three_zmod_two_eq_bot :
    let b₀ := principalBlockIdempotent (IsLocalRing.ResidueField ℤ_[3]) (Multiplicative (ZMod 2))
    Nontrivial (Multiplicative (ZMod 2)) ∧
      Ring.IsBlockIdempotent (1 - b₀) ∧
      ordinaryBlockKernel (IsLocalRing.residue_surjective (R := ℤ_[3]))
        (IsLocalRing.ker_residue (R := ℤ_[3])) (1 - b₀) = ⊥ := by
  set F₃ := IsLocalRing.ResidueField ℤ_[3]
  have : CharP F₃ 3 := charP_residueField_padicInt 3
  set G := Multiplicative (ZMod 2)
  let g₁ : G := Multiplicative.ofAdd 1
  have hg₁_sq : g₁ * g₁ = 1 := by decide
  have hg₁_ne : (1 : G) ≠ g₁ := by decide
  have hchar3 : (3 : F₃) = 0 := by exact_mod_cast CharP.cast_eq_zero F₃ 3
  have h21 : (2 + 1 : F₃) = 0 := by rw [(by norm_num : (2 + 1 : F₃) = 3), hchar3]
  have h22 : (2 + 2 : F₃) = 1 := by linear_combination h21
  have h2m2 : (2 * 2 : F₃) = 1 := by linear_combination h21
  have h2ne0 : (2 : F₃) ≠ 0 := fun h ↦
    one_ne_zero (α := F₃) (by linear_combination 2 * h - h2m2)
  have h1ne2 : (1 : F₃) ≠ 2 := fun h ↦
    one_ne_zero (α := F₃) (by linear_combination h21 + 2 * h)
  let e₁ : F₃[G] := single 1 2 + single g₁ 2
  let e₂ : F₃[G] := single 1 2 + single g₁ 1
  have hdecomp : ∀ x : F₃[G], x = single 1 (x.coeff 1) + single g₁ (x.coeff g₁) := fun x ↦ by
    ext g; rcases zmod_two_mul_cases' g with rfl | rfl <;>
      simp [coeff_single, g₁, hg₁_ne, hg₁_ne.symm]
  have hmul_ab : ∀ a₁ b₁ a₂ b₂ : F₃,
      (single (1 : G) a₁ + single g₁ b₁) * (single 1 a₂ + single g₁ b₂) =
        single 1 (a₁ * a₂ + b₁ * b₂) + single g₁ (a₁ * b₂ + b₁ * a₂) := fun a₁ b₁ a₂ b₂ ↦ by
    simp only [add_mul, mul_add, single_mul_single, one_mul, mul_one, hg₁_sq]
    have hswap : ∀ u v w t : F₃[G], (u + v) + (w + t) = (u + t) + (w + v) :=
      fun _ _ _ _ ↦ by abel
    rw [hswap, ← single_add, ← single_add]
  have he_sum : e₁ + e₂ = 1 := by
    dsimp only [e₁, e₂]; rw [add_add_add_comm, ← single_add, ← single_add, h22, h21,
      single_zero, add_zero, one_def]
  have he_mul : e₁ * e₂ = 0 := by
    dsimp only [e₁, e₂]
    rw [hmul_ab, show (2 * 2 + 2 * 1 : F₃) = 0 by linear_combination 2 * h21,
      show (2 * 1 + 2 * 2 : F₃) = 0 by linear_combination 2 * h21, single_zero, single_zero,
      add_zero]
  obtain ⟨he₁_id, he₂_id⟩ := IsIdempotentElem.of_mul_add he_mul he_sum
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ h2ne0 <| by
    simpa [e₁, coeff_single, g₁, hg₁_ne.symm] using congrArg (fun z : F₃[G] ↦ z.coeff 1) h0
  have he₂_ne : e₂ ≠ 0 := fun h0 ↦ h2ne0 <| by
    simpa [e₂, coeff_single, g₁, hg₁_ne.symm] using congrArg (fun z : F₃[G] ↦ z.coeff 1) h0
  have he₁_block : Ring.IsBlockIdempotent e₁ :=
    isBlockIdempotent_of_mul_eq_smul he₁_ne he₁_id fun x ↦ ⟨x.coeff 1 + x.coeff g₁, by
      conv_lhs => rw [hdecomp x]
      dsimp only [e₁]; rw [hmul_ab, smul_add, smul_single, smul_single, smul_eq_mul]
      congr 2 <;> ring⟩
  have he₂_block : Ring.IsBlockIdempotent e₂ :=
    isBlockIdempotent_of_mul_eq_smul he₂_ne he₂_id fun x ↦ ⟨x.coeff 1 - x.coeff g₁, by
      conv_lhs => rw [hdecomp x]
      dsimp only [e₂]; rw [hmul_ab, smul_add, smul_single, smul_single, smul_eq_mul]
      congr 2
      · linear_combination x.coeff g₁ * h21
      · linear_combination x.coeff g₁ * h21⟩
  have hb₀_eq : e₁ = principalBlockIdempotent F₃ G :=
    eq_principalBlockIdempotent_iff.mpr ⟨he₁_block, by
      dsimp only [e₁]; rw [map_add, MonoidAlgebra.augmentation_single,
        MonoidAlgebra.augmentation_single, h22]⟩
  have hsub_eq : 1 - principalBlockIdempotent F₃ G = e₂ := by
    rw [← hb₀_eq, ← he_sum, add_sub_cancel_left]
  have hb₁ : Ring.IsBlockIdempotent (1 - principalBlockIdempotent F₃ G) := hsub_eq ▸ he₂_block
  refine ⟨⟨1, g₁, hg₁_ne⟩, hb₁, eq_bot_iff.mpr fun g hg ↦ ?_⟩
  rcases zmod_two_mul_cases' g with rfl | rfl
  · exact Subgroup.one_mem ⊥
  · exfalso
    have hfix := single_mul_eq_of_mem_ordinaryBlockKernel (R := ℤ_[3]) (F := F₃) (G := G)
      IsLocalRing.residue_surjective IsLocalRing.ker_residue hb₁.mem_centralIdempotents hg
    rw [hsub_eq] at hfix
    have h1 := congrArg (fun z : F₃[G] ↦ z.coeff 1) hfix
    dsimp only [e₂] at h1
    rw [mul_add, single_mul_single, single_mul_single, mul_one, hg₁_sq] at h1
    exact h1ne2 (by simpa [coeff_single, g₁, hg₁_ne, hg₁_ne.symm] using h1)

end Witnesses

end MonoidAlgebra

end
