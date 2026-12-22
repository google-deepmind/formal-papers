module

public import PaperLib.GroupTheory.Finite.Fitting
public import PaperLib.RepresentationTheory.BrauerBlock.BrauerCharacter
public import PaperLib.RepresentationTheory.BrauerBlock.OrdinaryBlockKernel

import PaperLib.RepresentationTheory.BrauerBlock.CoprimeRadical
import TauCeti.RepresentationTheory.GrothendieckGroup.Artinian
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.PGroup
import TauCeti.RepresentationTheory.PGroupInvariants

/-!
# Modular Block Kernels and Central-Norm Corner Algebras

For a finite group $G$ and prime $p$, this module defines the modular (Brauer) block kernel
$\mathrm{Ker}(B^*) = \bigcap_{\varphi \in \mathrm{IBr}(B)} \ker(V_\varphi)$, identifies the global
modular kernel $\bigcap_{\varphi \in \mathrm{IBr}(G)} \ker(V_\varphi)$ with $O_p(G)$, proves
Brauer's block kernel quotient theorem $\mathrm{Ker}(B^*) / \mathrm{Ker}(B) = O_p(G /
\mathrm{Ker}(B))$ over a characteristic-zero $p$-modular system, constructs the central-norm
idempotent $e_N = |N|^{-1} \sum_{x \in N} x \in F[G]$ and corner algebra equivalence
$e_N F[G] e_N \simeq_F F[G / N]$ for $N \trianglelefteq G$ with $p \nmid |N|$, and provides
`[Nontrivial]` separation witnesses on $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ at
$p = 2$ and $p = 3$.

## Main declarations

* `Subgroup.piCore_singleton_eq_pCore`, `Representation.ofModule_apply_eq_one_iff`,
  `Representation.mem_ker_ofModule_iff`, `MonoidAlgebra.belongsToBlock_one`,
  `MonoidAlgebra.normal_isPGroup_le_ker_ofModule`, `MonoidAlgebra.quotientLift_isIrreducible`,
  `MonoidAlgebra.comap_pCore_le_ker_ofModule_of_le`.
* `MonoidAlgebra.brauerBlockKernel`, `MonoidAlgebra.brauerBlockKernel_one_eq_pCore`,
  `MonoidAlgebra.mem_brauerBlockKernel_iff_forall_isSimpleModule`,
  `MonoidAlgebra.brauerBlockKernel_eq_iInf_ker_of_isExhaustiveSimpleFamily`,
  `MonoidAlgebra.exists_pow_p_mem_leftMulStabilizer_of_mem_brauerBlockKernel`,
  `MonoidAlgebra.iInf_ker_of_isExhaustiveSimpleFamily_eq_pCore`.
* `MonoidAlgebra.ordinaryBlockKernel_le_brauerBlockKernel`,
  `TauCeti.brauerCharacter_apply_eq_apply_one_of_mem_ker`,
  `MonoidAlgebra.map_brauerBlockKernel_eq_piCore`,
  `MonoidAlgebra.brauerBlockKernel_eq_comap_piCore`.
* `MonoidAlgebra.normCentralIdempotent`, `MonoidAlgebra.single_mul_normCentralIdempotent`,
  `MonoidAlgebra.normCentralIdempotent_mem_centralIdempotents_and_augmentation`,
  `MonoidAlgebra.mapDomainAlgHom_normCentralIdempotent`,
  `MonoidAlgebra.eq_zero_of_mul_normCentralIdempotent_of_mapDomainAlgHom_eq_zero`,
  `MonoidAlgebra.normCentralIdempotentCornerAlgEquiv`,
  `MonoidAlgebra.brauerBlockKernel_and_normCentralIdempotent_cyclicTwo_witness`.
-/

public section

open CategoryTheory
open scoped MonoidAlgebra Pointwise IsMulCommutative

universe u v w

/-! ### 1. Modular Block Kernels, Normal $p$-Subgroups, and the Global Modular Kernel $O_p(G)$ -/

/-- At a prime $p$, the $\{p\}$-core $O_{\{p\}}(G)$ coincides with the $p$-core $O_p(G)$. -/
@[grind =]
theorem Subgroup.piCore_singleton_eq_pCore (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] :
    Subgroup.piCore {p} G = Subgroup.pCore p G := by
  rw [Subgroup.piCore_def, Subgroup.pCore_def]
  congr 1; ext N
  exact and_congr_right' isPiGroup_singleton_iff_isPGroup

/-- `_root_.Representation.ofModule M g = 1` iff `single g 1` fixes every element of `M`. -/
@[simp, grind =]
theorem Representation.ofModule_apply_eq_one_iff {k G M : Type*} [CommSemiring k] [Group G]
    [AddCommMonoid M] [Module k[G] M] {g : G} :
    _root_.Representation.ofModule (k := k) (G := G) M g = 1 ↔
      ∀ m : M, MonoidAlgebra.single g (1 : k) • m = m := by
  rw [LinearMap.ext_iff]
  refine ⟨fun h m ↦ ?_, fun h m ↦ ?_⟩
  · have hm := h ((RestrictScalars.addEquiv k k[G] M).symm m)
    rw [← _root_.Representation.asAlgebraHom_single_one,
      _root_.Representation.ofModule_asAlgebraHom_apply_apply, AddEquiv.apply_symm_apply,
      one_apply_eq_self] at hm
    exact (RestrictScalars.addEquiv k k[G] M).symm.injective hm
  · rw [← _root_.Representation.asAlgebraHom_single_one,
      _root_.Representation.ofModule_asAlgebraHom_apply_apply, h, AddEquiv.symm_apply_apply,
      one_apply_eq_self]

/-- Membership in `(_root_.Representation.ofModule M).ker` via `single g 1`. -/
@[grind =]
theorem Representation.mem_ker_ofModule_iff {k G M : Type*} [CommSemiring k] [Group G]
    [AddCommMonoid M] [Module k[G] M] {g : G} :
    g ∈ (_root_.Representation.ofModule (k := k) (G := G) M).ker ↔
      ∀ m : M, MonoidAlgebra.single g (1 : k) • m = m := by
  rw [MonoidHom.mem_ker, Representation.ofModule_apply_eq_one_iff]

namespace MonoidAlgebra

/-- Every `k[G]`-module belongs to `1 : k[G]`. -/
theorem belongsToBlock_one {k G M : Type*} [Semiring k] [Monoid G] [AddCommMonoid M]
    [Module k[G] M] : BelongsToBlock (1 : k[G]) M :=
  belongsToBlock_iff.mpr (one_smul k[G])

/-- Every finite normal $p$-subgroup $P \trianglelefteq G$ acts trivially on every simple
$F[G]$-module in characteristic $p$. -/
theorem normal_isPGroup_le_ker_ofModule {F : Type u} {G : Type v} {p : ℕ} [Field F] [CharP F p]
    [Fact p.Prime] [Group G] {P : Subgroup G} [P.Normal] [Finite P] (hP : IsPGroup p P)
    (M : Type w) [AddCommGroup M] [Module F[G] M] [IsSimpleModule F[G] M] :
    P ≤ (_root_.Representation.ofModule (k := F) (G := G) M).ker := by
  let _ : Module F M := Module.restrictScalars F F[G] M
  have : IsScalarTower F F[G] M := IsScalarTower.restrictScalars F F[G] M
  let ρ := _root_.Representation.ofModule' (k := F) (G := G) M
  have hρ : ρ.IsIrreducible := (TauCeti.Representation.isIrreducible_ofModule'_iff M).mpr ‹_›
  have hcomp := hρ.comp_eq_trivial_of_isPGroup p P hP
  exact fun g hg ↦ Representation.mem_ker_ofModule_iff.mpr fun m ↦
    LinearMap.congr_fun (DFunLike.congr_fun hcomp ⟨g, hg⟩) m

section BrauerBlockKernelDef

variable {k : Type u} {G : Type v} [CommRing k] [Group G]

/-- The **modular (Brauer) block kernel** $\mathrm{Ker}(B^*) \le G$ of `b : k[G]`: the intersection
of the representation kernels of all simple cyclic quotients `k[G] ⧸ 𝔪` belonging to `b`. -/
noncomputable def brauerBlockKernel (b : k[G]) : Subgroup G :=
  ⨅ 𝔪 : {𝔪 : Ideal k[G] // IsSimpleModule k[G] (k[G] ⧸ 𝔪) ∧ BelongsToBlock b (k[G] ⧸ 𝔪)},
    (_root_.Representation.ofModule (k := k) (G := G) (k[G] ⧸ 𝔪.val)).ker

/-- Definitional formula for `MonoidAlgebra.brauerBlockKernel`. -/
theorem brauerBlockKernel_def (b : k[G]) :
    brauerBlockKernel b =
      ⨅ 𝔪 : {𝔪 : Ideal k[G] // IsSimpleModule k[G] (k[G] ⧸ 𝔪) ∧ BelongsToBlock b (k[G] ⧸ 𝔪)},
        (_root_.Representation.ofModule (k := k) (G := G) (k[G] ⧸ 𝔪.val)).ker := (rfl)

/-- `brauerBlockKernel b` is a normal subgroup of `G` for every `b : k[G]`. -/
instance instNormalBrauerBlockKernel (b : k[G]) : (brauerBlockKernel b).Normal := by
  rw [brauerBlockKernel_def]
  exact Subgroup.normal_iInf_normal fun _ ↦ MonoidHom.normal_ker _

/-- Elementwise characterization of `MonoidAlgebra.brauerBlockKernel` via simple quotients. -/
@[simp, grind =]
theorem mem_brauerBlockKernel_iff {b : k[G]} {g : G} :
    g ∈ brauerBlockKernel b ↔
      ∀ 𝔪 : Ideal k[G], IsSimpleModule k[G] (k[G] ⧸ 𝔪) → BelongsToBlock b (k[G] ⧸ 𝔪) →
        ∀ x : k[G] ⧸ 𝔪, single g (1 : k) • x = x := by
  rw [brauerBlockKernel_def, Subgroup.mem_iInf]
  exact ⟨fun h 𝔪 hS hB ↦ Representation.mem_ker_ofModule_iff.mp (h ⟨𝔪, hS, hB⟩),
    fun h ⟨𝔪, hS, hB⟩ ↦ Representation.mem_ker_ofModule_iff.mpr (h 𝔪 hS hB)⟩

/-- No simple `k[G]`-module belongs to `0 : k[G]`, so `brauerBlockKernel 0 = ⊤`. -/
@[simp, grind =]
theorem brauerBlockKernel_zero : brauerBlockKernel (0 : k[G]) = ⊤ := by
  rw [eq_top_iff]; rintro g -; rw [mem_brauerBlockKernel_iff]; intro 𝔪 hS hB
  have := @IsSimpleModule.nontrivial k[G] _ (k[G] ⧸ 𝔪) _ _ hS
  obtain ⟨x, hx⟩ := exists_ne (0 : k[G] ⧸ 𝔪)
  exact (hx ((belongsToBlock_iff.mp hB x).symm.trans (zero_smul k[G] x))).elim

/-- **Universal simple-module containment**: for any simple `k[G]`-module `M` in any universe
belonging to `b`, `brauerBlockKernel b` lies in `(_root_.Representation.ofModule M).ker`. -/
theorem brauerBlockKernel_le_ker_ofModule {b : k[G]} (M : Type w) [AddCommGroup M] [Module k[G] M]
    [IsSimpleModule k[G] M] (hM : BelongsToBlock b M) :
    brauerBlockKernel b ≤ (_root_.Representation.ofModule (k := k) (G := G) M).ker := by
  have := IsSimpleModule.nontrivial k[G] M
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  let φ : k[G] →ₗ[k[G]] M := LinearMap.toSpanSingleton k[G] M v
  let e : (k[G] ⧸ LinearMap.ker φ) ≃ₗ[k[G]] M :=
    φ.quotKerEquivOfSurjective (IsSimpleModule.toSpanSingleton_surjective k[G] hv)
  have hS : IsSimpleModule k[G] (k[G] ⧸ LinearMap.ker φ) := IsSimpleModule.congr e
  have hB : BelongsToBlock b (k[G] ⧸ LinearMap.ker φ) :=
    belongsToBlock_iff.mpr fun q ↦ e.injective (by rw [e.map_smul, belongsToBlock_iff.mp hM (e q)])
  intro g hg; rw [Representation.mem_ker_ofModule_iff]; intro m
  calc single g (1 : k) • m = e (single g (1 : k) • e.symm m) := by simp
    _ = m := by rw [mem_brauerBlockKernel_iff.mp hg (LinearMap.ker φ) hS hB _, e.apply_symm_apply]

/-- Every `g ∈ brauerBlockKernel b` fixes every element of any simple `k[G]`-module in `b`. -/
theorem single_smul_eq_of_mem_brauerBlockKernel {b : k[G]} {g : G} (hg : g ∈ brauerBlockKernel b)
    (M : Type w) [AddCommGroup M] [Module k[G] M] [IsSimpleModule k[G] M]
    (hM : BelongsToBlock b M) (m : M) :
    single g (1 : k) • m = m :=
  Representation.mem_ker_ofModule_iff.mp (brauerBlockKernel_le_ker_ofModule M hM hg) m

/-- Universe-polymorphic characterization of `MonoidAlgebra.brauerBlockKernel` across all simple
`k[G]`-modules in `Type (max u v w)`. -/
theorem mem_brauerBlockKernel_iff_forall_isSimpleModule {b : k[G]} {g : G} :
    g ∈ brauerBlockKernel b ↔
      ∀ (M : Type (max u v w)) [AddCommGroup M] [Module k[G] M] [IsSimpleModule k[G] M],
        BelongsToBlock b M → ∀ m : M, single g (1 : k) • m = m := by
  refine ⟨fun hg M _ _ _ hM m ↦ single_smul_eq_of_mem_brauerBlockKernel hg M hM m, fun h ↦ ?_⟩
  rw [mem_brauerBlockKernel_iff]; intro 𝔪 hS hB x
  have : IsSimpleModule k[G] (k[G] ⧸ 𝔪) := hS
  let e : ULift.{w} (k[G] ⧸ 𝔪) ≃ₗ[k[G]] (k[G] ⧸ 𝔪) := ULift.moduleEquiv
  have : IsSimpleModule k[G] (ULift.{w} (k[G] ⧸ 𝔪)) := IsSimpleModule.congr e
  have hBu : BelongsToBlock b (ULift.{w} (k[G] ⧸ 𝔪)) :=
    belongsToBlock_iff.mpr fun u ↦ e.injective (by rw [e.map_smul, belongsToBlock_iff.mp hB (e u)])
  exact congrArg e (h (ULift.{w} (k[G] ⧸ 𝔪)) hBu (e.symm x))

/-- At `b = 1`, `brauerBlockKernel (1 : k[G])` is the intersection of the kernels of all simple
cyclic quotients of `k[G]`. -/
theorem brauerBlockKernel_one_eq_iInf_ker :
    brauerBlockKernel (1 : k[G]) =
      ⨅ 𝔪 : {𝔪 : Ideal k[G] // IsSimpleModule k[G] (k[G] ⧸ 𝔪)},
        (_root_.Representation.ofModule (k := k) (G := G) (k[G] ⧸ 𝔪.val)).ker := by
  ext g
  simp only [mem_brauerBlockKernel_iff, belongsToBlock_one, forall_true_left, Subgroup.mem_iInf,
    Representation.mem_ker_ofModule_iff, Subtype.forall]

end BrauerBlockKernelDef

/-- For any exhaustive simple family `S : I → FGModuleCat k[G]`, `brauerBlockKernel b` equals the
intersection $\bigcap_{i : S_i \in \mathrm{IBr}(B)} \ker(S_i)$ over family members in `b`. -/
theorem brauerBlockKernel_eq_iInf_ker_of_isExhaustiveSimpleFamily {k G : Type u} [CommRing k]
    [Group G] {I : Type*} (S : I → FGModuleCat.{u} k[G]) [∀ i, IsSimpleModule k[G] (S i)]
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S) (b : k[G]) :
    brauerBlockKernel b =
      ⨅ i : {i : I // BelongsToBlock b (S i)},
        (_root_.Representation.ofModule (k := k) (G := G) (S i.val)).ker := by
  refine le_antisymm (le_iInf fun ⟨i, hi⟩ ↦ brauerBlockKernel_le_ker_ofModule (S i) hi)
    fun g hg ↦ mem_brauerBlockKernel_iff.mpr fun 𝔪 hS hB x ↦ ?_
  have : Module.Finite k[G] (k[G] ⧸ 𝔪) := Module.Finite.of_surjective 𝔪.mkQ 𝔪.mkQ_surjective
  obtain ⟨i, ⟨e⟩⟩ := (TauCeti.isExhaustiveSimpleFamily_iff S).mp hSexhaustive
    (FGModuleCat.of k[G] (k[G] ⧸ 𝔪)) hS
  have hi : BelongsToBlock b (S i) := belongsToBlock_iff.mpr fun s ↦
    e.symm.injective (by rw [e.symm.map_smul, belongsToBlock_iff.mp hB (e.symm s)])
  exact e.injective <| by
    rw [e.map_smul, Representation.mem_ker_ofModule_iff.mp (Subgroup.mem_iInf.mp hg ⟨i, hi⟩) (e x)]

section GlobalModularKernel

variable {F : Type u} {G : Type v} {p : ℕ} [Field F] [CharP F p] [Fact p.Prime] [Group G]
  [Finite G]

/-- For any central idempotent `b` of `F[G]` over a field `F` of prime characteristic `p` and finite
group `G`, every `z ∈ brauerBlockKernel b` has a $p$-power `z ^ p ^ m` fixing `b` under left
multiplication. -/
theorem exists_pow_p_mem_leftMulStabilizer_of_mem_brauerBlockKernel {b : F[G]}
    (hb : b ∈ TauCeti.centralIdempotents F[G]) {z : G} (hz : z ∈ brauerBlockKernel b) :
    ∃ m : ℕ, z ^ p ^ m ∈ leftMulStabilizer b := by
  let _ := Fintype.ofFinite G
  have : Module.Finite F F[G] := .of_basis (MonoidAlgebra.basis G F)
  have : IsArtinianRing F[G] := IsArtinianRing.of_finite F F[G]
  have : CharP F[G] p := charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective F F[G]) p
  let a : F[G] := (single z (1 : F) - 1) * b
  have ha_jac : a ∈ Ring.jacobson F[G] := by
    rw [← Ideal.jacobson_bot]
    refine Ideal.mem_sInf.mpr fun 𝔪 ⟨_, h𝔪_max⟩ ↦ ?_
    have hsimp : IsSimpleModule F[G] (F[G] ⧸ 𝔪) :=
      isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp h𝔪_max)
    have hact0 : a • (Submodule.Quotient.mk (1 : F[G]) : F[G] ⧸ 𝔪) = 0 := by
      rcases belongsToBlock_or_smul_eq_zero_of_isSimpleModule (S := F[G] ⧸ 𝔪) hb with hB | h0
      · dsimp only [a]
        rw [mul_smul, belongsToBlock_iff.mp hB _, sub_smul, one_smul,
          mem_brauerBlockKernel_iff.mp hz 𝔪 hsimp hB _, sub_self]
      · dsimp only [a]; rw [mul_smul, h0 _, smul_zero]
    rwa [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero] at hact0
  obtain ⟨m, hm⟩ := (IsSemiprimaryRing.isNilpotent : IsNilpotent (Ring.jacobson F[G]))
  have hm0 : a ^ m = 0 := by
    have hmem := Ideal.pow_mem_pow ha_jac m
    rwa [hm, Submodule.zero_eq_bot, Submodule.mem_bot] at hmem
  have hapow0 : a ^ p ^ m = 0 :=
    pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le hm0
  have hb_comm : Commute (single z (1 : F) - 1) b :=
    (TauCeti.mul_comm_of_mem_centralIdempotents hb _).symm
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero m (Fact.out : p.Prime).ne_zero)
  have hb_pow : b ^ p ^ m = b :=
    hk ▸ (TauCeti.isIdempotentElem_of_mem_centralIdempotents hb).pow_succ_eq k
  have hexp : a ^ p ^ m = (single (z ^ p ^ m) (1 : F) - 1) * b := by
    dsimp only [a]
    rw [hb_comm.mul_pow, hb_pow,
      sub_pow_expChar_pow_of_commute p m (Commute.one_right (single z (1 : F))), one_pow,
      single_pow, one_pow]
  rw [hexp, sub_mul, one_mul, sub_eq_zero] at hapow0
  exact ⟨m, mem_leftMulStabilizer_iff.mpr hapow0⟩

/-- **Global Modular Kernel Theorem**: over any field `F` of prime characteristic `p` and any finite
group `G`, `brauerBlockKernel (1 : F[G]) = Subgroup.pCore p G` ($O_p(G)$). -/
@[simp, grind =]
theorem brauerBlockKernel_one_eq_pCore :
    brauerBlockKernel (1 : F[G]) = Subgroup.pCore p G := by
  refine le_antisymm (Subgroup.le_pCore_of_normal_of_isPGroup fun z ↦ ?_) ?_
  · obtain ⟨m, hm⟩ :=
      exists_pow_p_mem_leftMulStabilizer_of_mem_brauerBlockKernel TauCeti.one_mem_centralIdempotents
        z.property
    have hm' : single (z.val ^ p ^ m) (1 : F) = single 1 (1 : F) :=
      ((mul_one _).symm.trans (mem_leftMulStabilizer_iff.mp hm)).trans one_def
    exact ⟨m, Subtype.ext (single_left_injective one_ne_zero hm')⟩
  · rw [brauerBlockKernel_one_eq_iInf_ker]
    refine le_iInf fun ⟨𝔪, hS⟩ ↦ ?_
    have : IsSimpleModule F[G] (F[G] ⧸ 𝔪) := hS
    exact normal_isPGroup_le_ker_ofModule (Subgroup.isPGroup_pCore p G) (F[G] ⧸ 𝔪)

/-- Variant of `brauerBlockKernel_one_eq_pCore` with `Subgroup.piCore {p} G`. -/
theorem brauerBlockKernel_one_eq_piCore :
    brauerBlockKernel (1 : F[G]) = Subgroup.piCore {p} G := by
  rw [brauerBlockKernel_one_eq_pCore, Subgroup.piCore_singleton_eq_pCore]

/-- The intersection of `(_root_.Representation.ofModule (F[G] ⧸ 𝔪)).ker` over all simple cyclic
quotients of `F[G]` equals `Subgroup.pCore p G`. -/
theorem iInf_ker_ofModule_simple_eq_pCore :
    (⨅ 𝔪 : {𝔪 : Ideal F[G] // IsSimpleModule F[G] (F[G] ⧸ 𝔪)},
      (_root_.Representation.ofModule (k := F) (G := G) (F[G] ⧸ 𝔪.val)).ker) =
      Subgroup.pCore p G := by
  rw [← brauerBlockKernel_one_eq_iInf_ker, brauerBlockKernel_one_eq_pCore]

end GlobalModularKernel

section ExhaustiveGlobalKernel

variable {F G : Type u} {p : ℕ} [Field F] [CharP F p] [Fact p.Prime] [Group G] [Finite G]
  {I : Type*} (S : I → FGModuleCat.{u} F[G]) [∀ i, IsSimpleModule F[G] (S i)]

/-- Exhaustive-family form of the global modular kernel theorem: $\bigcap_{i \in I} \ker(S_i) =
O_p(G)$. -/
theorem iInf_ker_of_isExhaustiveSimpleFamily_eq_pCore
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S) :
    (⨅ i : I, (_root_.Representation.ofModule (k := F) (G := G) (S i)).ker) =
      Subgroup.pCore p G := by
  have h1 := brauerBlockKernel_eq_iInf_ker_of_isExhaustiveSimpleFamily S hSexhaustive (1 : F[G])
  rw [brauerBlockKernel_one_eq_pCore] at h1
  refine (?_ : _ = ⨅ i : {i : I // BelongsToBlock (1 : F[G]) (S i)},
    (_root_.Representation.ofModule (k := F) (G := G) (S i.val)).ker).trans h1.symm
  ext g; simp only [Subgroup.mem_iInf, Subtype.forall, belongsToBlock_one, forall_true_left]

/-- Exhaustive-family form of the global modular kernel theorem with `Subgroup.piCore {p} G`. -/
theorem iInf_ker_of_isExhaustiveSimpleFamily_eq_piCore
    (hSexhaustive : TauCeti.IsExhaustiveSimpleFamily S) :
    (⨅ i : I, (_root_.Representation.ofModule (k := F) (G := G) (S i)).ker) =
      Subgroup.piCore {p} G := by
  rw [iInf_ker_of_isExhaustiveSimpleFamily_eq_pCore S hSexhaustive,
    Subgroup.piCore_singleton_eq_pCore]

end ExhaustiveGlobalKernel

/-! ### 2. Brauer's Block Kernel Quotient Theorem -/

section BrauerBlockKernelQuotient

/-- **Containment $\mathrm{Ker}(B) \le \mathrm{Ker}(B^*)$**: over any Henselian reduction
`algebraMap R F` of kernel `I`, `ordinaryBlockKernel hπ hI b ≤ brauerBlockKernel b`. -/
theorem ordinaryBlockKernel_le_brauerBlockKernel {R F G : Type*} [CommRing R] [CommRing F]
    [Algebra R F] [Group G] [Finite G] {I : Ideal R} [HenselianRing R I]
    (hπ : Function.Surjective (algebraMap R F)) (hI : RingHom.ker (algebraMap R F) = I)
    (b : F[G]) :
    ordinaryBlockKernel hπ hI b ≤ brauerBlockKernel b := by
  by_cases hb : b ∈ TauCeti.centralIdempotents F[G]
  · intro g hg; rw [mem_brauerBlockKernel_iff]; intro 𝔪 _ hB x
    calc single g (1 : F) • x = single g (1 : F) • (b • x) := by rw [belongsToBlock_iff.mp hB x]
      _ = (single g (1 : F) * b) • x := (mul_smul _ b x).symm
      _ = x := by rw [single_mul_eq_of_mem_ordinaryBlockKernel hπ hI hb hg,
            belongsToBlock_iff.mp hB x]
  · rw [ordinaryBlockKernel_eq_bot_of_notMem hπ hI hb]; exact bot_le

/-- Descending an irreducible representation `ρ` of `G` across a normal subgroup `N ≤ ρ.ker` yields
an irreducible representation of `G ⧸ N`. -/
theorem quotientLift_isIrreducible {F : Type u} {G : Type v} {V : Type w} [Field F]
    [Group G] [AddCommGroup V] [Module F V] {ρ : _root_.Representation F G V}
    (hρ : ρ.IsIrreducible) {N : Subgroup G} [N.Normal] (hN : N ≤ ρ.ker) :
    _root_.Representation.IsIrreducible (QuotientGroup.lift N ρ hN) := by
  let ρQ : _root_.Representation F (G ⧸ N) V := QuotientGroup.lift N ρ hN
  let iso : Subrepresentation ρQ ≃o Subrepresentation ρ :=
    { toFun := fun W ↦ ⟨W.toSubmodule, fun g ↦ W.apply_mem_toSubmodule (QuotientGroup.mk' N g)⟩
      invFun := fun W ↦ ⟨W.toSubmodule, fun q ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q; exact W.apply_mem_toSubmodule g⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  exact iso.isSimpleOrder_iff.mpr hρ

/-- If a normal subgroup `N` of a finite group `G` acts trivially on a simple `F[G]`-module `M` in
prime characteristic `p`, then the preimage of `Subgroup.pCore p (G ⧸ N)` in `G` also acts trivially
on `M`. -/
theorem comap_pCore_le_ker_ofModule_of_le {F : Type u} {G : Type v} {p : ℕ} [Field F]
    [CharP F p] [Fact p.Prime] [Group G] [Finite G] {N : Subgroup G} [N.Normal]
    (M : Type w) [AddCommGroup M] [Module F[G] M] [IsSimpleModule F[G] M]
    (hN : N ≤ (_root_.Representation.ofModule (k := F) (G := G) M).ker) :
    (Subgroup.pCore p (G ⧸ N)).comap (QuotientGroup.mk' N) ≤
      (_root_.Representation.ofModule (k := F) (G := G) M).ker := by
  let _ : Module F M := Module.restrictScalars F F[G] M
  have : IsScalarTower F F[G] M := IsScalarTower.restrictScalars F F[G] M
  let ρ := _root_.Representation.ofModule' (k := F) (G := G) M
  have hρ : ρ.IsIrreducible := (TauCeti.Representation.isIrreducible_ofModule'_iff M).mpr ‹_›
  have hN' : N ≤ ρ.ker := fun g hg ↦ LinearMap.ext fun m ↦
    Representation.mem_ker_ofModule_iff.mp (hN hg) m
  have hρQ : _root_.Representation.IsIrreducible (QuotientGroup.lift N ρ hN') :=
    quotientLift_isIrreducible hρ hN'
  have hcomp := hρQ.comp_eq_trivial_of_isPGroup p (Subgroup.pCore p (G ⧸ N))
    (Subgroup.isPGroup_pCore p (G ⧸ N))
  exact fun g hg ↦ Representation.mem_ker_ofModule_iff.mpr fun m ↦
    LinearMap.congr_fun (DFunLike.congr_fun hcomp ⟨QuotientGroup.mk' N g, hg⟩) m

section PModularSystem

variable {p : ℕ} {R K F G : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Field F] [Algebra R F] [Fact p.Prime] [CharP F p] [Group G] [Finite G]
  (hπ_surj : Function.Surjective (algebraMap R F))
  (hπ_ker : RingHom.ker (algebraMap R F) = IsLocalRing.maximalIdeal R)

/-- If a $p$-regular element `g` lies in `(_root_.Representation.ofModule M).ker`, then the Brauer
character of `M` at `g` equals its degree at `1`. -/
theorem _root_.TauCeti.brauerCharacter_apply_eq_apply_one_of_mem_ker (M : FGModuleCat.{u} F[G])
    {g : pRegularSet p G}
    (hg : g.val ∈ (_root_.Representation.ofModule (k := F) (G := G) M).ker) :
    TauCeti.brauerCharacter (p := p) (K := K) hπ_surj hπ_ker M g =
      TauCeti.brauerCharacter (p := p) (K := K) hπ_surj hπ_ker M 1 := by
  let _ := Fintype.ofFinite G
  have : Module.Finite F F[G] := .of_basis (MonoidAlgebra.basis G F)
  let H := Subgroup.zpowers g.val
  let _ : Finite H := g.property.finite_zpowers
  let _ : Module F M.obj := Module.restrictScalars F F[G] M.obj
  have : IsScalarTower F F[G] M.obj := IsScalarTower.restrictScalars F F[G] M.obj
  have : Module.Finite F[G] M.obj := M.property
  have : FiniteDimensional F M.obj := Module.Finite.trans F[G] M.obj
  let V : FDRep F G := FDRep.of (_root_.Representation.ofModule' (k := F) (G := G) M.obj)
  let _ : Module.Finite F[G] (_root_.Representation.asModule V.ρ) :=
    Module.Finite.of_restrictScalars_finite F F[G] _
  have hV : TauCeti.fdRepK0RingEquiv F G (TauCeti.ExactK0.of V) = TauCeti.ExactK0.of M := by
    rw [TauCeti.fdRepK0RingEquiv_of]
    exact TauCeti.ExactK0.of_congr
      (TauCeti.Representation.ofModule'AsModuleEquiv M.obj).toFGModuleCatIso
  let VH : FDRep F H := (Action.res (FGModuleCat F) H.subtype).obj V
  let _ : Module.Finite F[H] (_root_.Representation.asModule VH.ρ) :=
    Module.Finite.of_restrictScalars_finite F F[H] _
  have hH_ker : H ≤ (_root_.Representation.ofModule (k := F) (G := G) M).ker :=
    Subgroup.zpowers_le.mpr hg
  have hVH_pow : ∀ h : H, ∃ n : ℕ, VH.ρ h ^ p ^ n = 1 := fun h ↦
    ⟨0, LinearMap.ext fun m ↦ by
      rw [pow_zero, pow_one, one_apply_eq_self]
      exact Representation.mem_ker_ofModule_iff.mp (hH_ker h.property) m⟩
  have hres_eq : TauCeti.resK0 F H.subtype (TauCeti.ExactK0.of M) =
      TauCeti.resK0 F H.subtype ((Module.finrank F M.obj : ℤ) •
        (1 : TauCeti.ExactK0 (TauCeti.finiteModulesExactStructure F[G]))) := by
    rw [← hV, TauCeti.resK0_fdRepK0RingEquiv_of, TauCeti.fdRepK0RingEquiv_of]
    have htriv := TauCeti.exactK0_asModule_eq_finrank_nsmul_of_forall_pow_eq_one (k := F) (G := H)
      p VH.ρ hVH_pow
    change TauCeti.ExactK0.of (FGModuleCat.of F[H] (_root_.Representation.asModule VH.ρ)) = _
    rw [htriv, ← TauCeti.exactK0_one_eq_of_trivial, ← natCast_zsmul, map_zsmul,
      ← TauCeti.coe_resK0RingHom, map_one]; rfl
  rw [TauCeti.brauerCharacter_apply_one, TauCeti.brauerCharacter_def,
    TauCeti.brauerCharacterK0_apply, hres_eq, ← TauCeti.brauerCharacterK0_apply, map_zsmul,
    map_one, Pi.smul_apply, Pi.one_apply, zsmul_one, Int.cast_natCast]

/-- Every $p$-regular element of `brauerBlockKernel b` (`hb : b ∈ TauCeti.centralIdempotents F[G]`)
over a characteristic-zero $p$-modular system `(K, R, F)` lies in
`ordinaryBlockKernel hπ_surj hπ_ker b`. -/
theorem mem_ordinaryBlockKernel_of_mem_brauerBlockKernel_of_isPRegularElem [CharZero K] {b : F[G]}
    (hb : b ∈ TauCeti.centralIdempotents F[G]) {x : G} (hx_ker : x ∈ brauerBlockKernel b)
    (hx_reg : IsPRegularElem p x) :
    x ∈ ordinaryBlockKernel hπ_surj hπ_ker b := by
  let _ := Fintype.ofFinite G
  have : Module.Finite K K[G] := .of_basis (MonoidAlgebra.basis G K)
  have : IsNoetherianRing K[G] := IsNoetherianRing.of_finite K K[G]
  have : IsArtinianRing F[G] := IsArtinianRing.of_finite F F[G]
  set bLift := centralLift hπ_surj hπ_ker hb
  set eK := mapRingHom G (algebraMap R K) bLift
  rw [mem_ordinaryBlockKernel_iff_mapRingHom hπ_surj hπ_ker
    (FaithfulSMul.algebraMap_injective R K) hb]
  have heK_cent : eK ∈ TauCeti.centralIdempotents K[G] := by
    refine TauCeti.mem_centralIdempotents.mpr
      ⟨(isIdempotentElem_centralLift hπ_surj hπ_ker hb).map (mapRingHom G (algebraMap R K)),
        Subring.mem_center_iff.mpr fun y ↦ ?_⟩
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => rw [add_mul, mul_add, hu, hv]
    | single m s =>
      have hcomm : single m (1 : K) * eK = eK * single m (1 : K) := by
        rw [← map_one (algebraMap R K), ← mapRingHom_single, ← map_mul, ← map_mul,
          TauCeti.mul_comm_of_mem_centralIdempotents
            (centralLift_mem_centralIdempotents hπ_surj hπ_ker hb)]
      have hsingle : single m s = single m (1 : K) * algebraMap K K[G] s := by simp
      rw [hsingle, mul_assoc, Algebra.commute_algebraMap_left, ← mul_assoc, hcomm, mul_assoc]
  let W : Ideal K[G] := Ideal.span {eK}
  have : Module.Finite K[G] W := inferInstance
  have : FiniteDimensional K W := Module.Finite.trans K[G] W
  let σ := _root_.Representation.ofModule' (k := K) (G := G) W
  let V : FDRep K G := FDRep.of σ
  have hW_block : BelongsToBlock eK W := belongsToBlock_iff.mpr fun w ↦ Subtype.ext <| by
    change eK * w.val = w.val
    rw [TauCeti.mul_comm_of_mem_centralIdempotents heK_cent w.val,
      (TauCeti.mem_span_singleton_iff_mul_eq_self
        (TauCeti.isIdempotentElem_of_mem_centralIdempotents heK_cent)).mp w.property]
  obtain ⟨n, S, hS, hSnoniso, hSexhaustive⟩ := TauCeti.exists_isExhaustiveSimpleFamily F[G]
  let _ : ∀ i, IsSimpleModule F[G] (S i) := hS
  have hd_zero : ∀ i : Fin n, ¬ BelongsToBlock b (S i) →
      TauCeti.jordanHolderCoordinate F[G] (S i)
        (TauCeti.decompositionMapK0 (K := K) hπ_surj hπ_ker
          (TauCeti.fdRepK0RingEquiv K G (TauCeti.ExactK0.of V))) = 0 := fun i hnot ↦ by
    have : Module.IsTorsionFree R (V : Type u) := .trans_faithfulSMul R K (V : Type u)
    obtain ⟨L, -, hfin, hfree, ⟨eL⟩⟩ :=
      TauCeti.exists_stableLattice_of_finiteDimensional (R := R) V.ρ
    let _ : Module.Finite R L.toSubmodule := hfin
    let _ : Module.Free R L.toSubmodule := hfree
    let _ : Module.Finite F[G] (_root_.Representation.baseChange F L.toRepresentation).asModule :=
      Module.Finite.of_restrictScalars_finite F F[G] _
    rw [TauCeti.decompositionMapK0_fdRepK0RingEquiv_of hπ_surj hπ_ker V
        (L := L.toSubmodule) L.toRepresentation eL,
      TauCeti.jordanHolderCoordinate_of]
    have hV_b : _root_.Representation.asAlgebraHom V.ρ eK = 1 := LinearMap.ext fun w ↦ by
      rw [FDRep.of_ρ', TauCeti.Representation.asAlgebraHom_ofModule'_apply, one_apply_eq_self]
      exact belongsToBlock_iff.mp hW_block w
    have hL_b : L.toRepresentation.asAlgebraHom bLift = 1 := LinearMap.ext fun z ↦ Subtype.ext <| by
      have happ : ((L.toRepresentation.asAlgebraHom bLift z : L.toSubmodule) : (V : Type u)) =
          _root_.Representation.asAlgebraHom V.ρ eK z.val := by
        dsimp only [eK]
        induction bLift using MonoidAlgebra.induction_linear with
        | zero => simp
        | add u v hu hv => simp [hu, hv]
        | single g c =>
          rw [_root_.Representation.asAlgebraHom_single, mapRingHom_single,
            _root_.Representation.asAlgebraHom_single, LinearMap.smul_apply, LinearMap.smul_apply,
            Submodule.coe_smul_of_tower, algebraMap_smul]
          congr 1
          simp [Subrepresentation.toRepresentation_apply,
            _root_.Representation.restrictScalars_apply]
      rw [happ, hV_b, Module.End.one_eq_id, LinearMap.id_apply, Module.End.one_eq_id,
        LinearMap.id_apply]
    have hF_b : BelongsToBlock b
        (_root_.Representation.baseChange F L.toRepresentation).asModule := by
      rw [belongsToBlock_asModule_iff, ← mapRingHom_centralLift hπ_surj hπ_ker hb]
      have hbc : (_root_.Representation.baseChange F L.toRepresentation).asAlgebraHom
          (mapRingHom G (algebraMap R F) bLift) =
          (L.toRepresentation.asAlgebraHom bLift).baseChange F := by
        induction bLift using MonoidAlgebra.induction_linear with
        | zero => simp
        | add u v hu hv => rw [map_add, map_add, map_add, LinearMap.baseChange_add, hu, hv]
        | single g c => ext z; simp [mapRingHom_single, _root_.Representation.asAlgebraHom_single]
      rw [hbc, hL_b, Module.End.one_eq_id, LinearMap.baseChange_id, Module.End.one_eq_id]
    exact mod_cast jordanHolderMultiplicity_eq_zero_of_belongsToBlock hb hF_b hnot
  have hch_eq : V.character x = V.character 1 := by
    let xReg : pRegularSet p G := ⟨x, mem_pRegularSet.mpr hx_reg⟩
    change V.character xReg.val = V.character (1 : pRegularSet p G).val
    rw [TauCeti.character_fdRep_eq_sum_brauerCharacter (p := p) hπ_surj hπ_ker V S hSnoniso
        hSexhaustive xReg,
      TauCeti.character_fdRep_eq_sum_brauerCharacter (p := p) hπ_surj hπ_ker V S hSnoniso
        hSexhaustive 1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : BelongsToBlock b (S i)
    · rw [TauCeti.brauerCharacter_apply_eq_apply_one_of_mem_ker hπ_surj hπ_ker (S i)
        (brauerBlockKernel_le_ker_ofModule (S i) hi hx_ker)]
    · rw [hd_zero i hi, Int.cast_zero, zero_mul, zero_mul]
  have hx_V : x ∈ V.ρ.ker :=
    (FDRep.mem_ker_iff_char_eq_of_charZero V (isOfFinOrder_of_finite x)).mpr hch_eq
  exact congrArg Subtype.val
    (LinearMap.congr_fun (MonoidHom.mem_ker.mp hx_V) ⟨eK, Ideal.mem_span_singleton_self eK⟩)

/-- **Brauer's Block Kernel Quotient Theorem (`comap` form, central idempotent generality)**:
`brauerBlockKernel b` is the preimage in `G` of $O_{\{p\}}(G / \mathrm{Ker}(B))$. -/
theorem brauerBlockKernel_eq_comap_piCore_of_mem_centralIdempotents [CharZero K] {b : F[G]}
    (hb : b ∈ TauCeti.centralIdempotents F[G]) :
    brauerBlockKernel b =
      (Subgroup.piCore {p} (G ⧸ ordinaryBlockKernel hπ_surj hπ_ker b)).comap
        (QuotientGroup.mk' (ordinaryBlockKernel hπ_surj hπ_ker b)) := by
  set N := ordinaryBlockKernel hπ_surj hπ_ker b
  rw [Subgroup.piCore_singleton_eq_pCore]
  refine le_antisymm ?_ ?_
  · rw [← Subgroup.map_le_iff_le_comap]
    have : ((brauerBlockKernel b).map (QuotientGroup.mk' N)).Normal :=
      Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective N)
    refine Subgroup.le_pCore_of_normal_of_isPGroup fun q ↦ ?_
    obtain ⟨y, hy, hyq⟩ := Subgroup.mem_map.mp q.property
    have hm_pos : 0 < orderOf y := orderOf_pos_iff.mpr (isOfFinOrder_of_finite y)
    let a := (orderOf y).factorization p
    let m' := ordCompl[p] (orderOf y)
    have hndvd_m' : ¬ p ∣ m' := Nat.not_dvd_ordCompl (Fact.out : p.Prime) hm_pos.ne'
    have hdvd_m' : orderOf (y ^ p ^ a) ∣ m' := orderOf_dvd_of_pow_eq_one
      (by rw [← pow_mul, Nat.ordProj_mul_ordCompl_eq_self, pow_orderOf_eq_one])
    have hy_reg : IsPRegularElem p (y ^ p ^ a) := (isPRegularElem_of_prime_iff Fact.out _).mpr
      ⟨isOfFinOrder_of_finite _, fun hd ↦ hndvd_m' (hd.trans hdvd_m')⟩
    have hy_N : y ^ p ^ a ∈ N :=
      mem_ordinaryBlockKernel_of_mem_brauerBlockKernel_of_isPRegularElem (K := K) hπ_surj hπ_ker hb
        (pow_mem hy (p ^ a)) hy_reg
    refine ⟨a, Subtype.ext ?_⟩
    change (q : G ⧸ N) ^ p ^ a = 1
    rw [← hyq, ← map_pow, QuotientGroup.mk'_apply]
    exact (QuotientGroup.eq_one_iff _).mpr hy_N
  · rw [brauerBlockKernel_def]
    refine le_iInf fun ⟨𝔪, hS, hB⟩ ↦ ?_
    have : IsSimpleModule F[G] (F[G] ⧸ 𝔪) := hS
    exact comap_pCore_le_ker_ofModule_of_le (F[G] ⧸ 𝔪)
      ((ordinaryBlockKernel_le_brauerBlockKernel hπ_surj hπ_ker b).trans
        (brauerBlockKernel_le_ker_ofModule (F[G] ⧸ 𝔪) hB))

/-- **Brauer's Block Kernel Quotient Theorem (`map` form, central idempotent generality)**:
$\mathrm{Ker}(B^*) / \mathrm{Ker}(B) = O_{\{p\}}(G / \mathrm{Ker}(B))$. -/
theorem map_brauerBlockKernel_eq_piCore_of_mem_centralIdempotents [CharZero K] {b : F[G]}
    (hb : b ∈ TauCeti.centralIdempotents F[G]) :
    (brauerBlockKernel b).map (QuotientGroup.mk' (ordinaryBlockKernel hπ_surj hπ_ker b)) =
      Subgroup.piCore {p} (G ⧸ ordinaryBlockKernel hπ_surj hπ_ker b) := by
  rw [brauerBlockKernel_eq_comap_piCore_of_mem_centralIdempotents (K := K) hπ_surj hπ_ker hb,
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _)]

/-- **Brauer's Block Kernel Quotient Theorem (`map` form)**:
$\mathrm{Ker}(B^*) / \mathrm{Ker}(B) = O_{\{p\}}(G / \mathrm{Ker}(B))$ for block idempotents. -/
theorem map_brauerBlockKernel_eq_piCore [CharZero K] {b : F[G]} (hb : Ring.IsBlockIdempotent b) :
    (brauerBlockKernel b).map (QuotientGroup.mk' (ordinaryBlockKernel hπ_surj hπ_ker b)) =
      Subgroup.piCore {p} (G ⧸ ordinaryBlockKernel hπ_surj hπ_ker b) :=
  map_brauerBlockKernel_eq_piCore_of_mem_centralIdempotents (K := K) hπ_surj hπ_ker
    hb.mem_centralIdempotents

/-- **Brauer's Block Kernel Quotient Theorem (`map` form with `Subgroup.pCore`)**. -/
theorem map_brauerBlockKernel_eq_pCore [CharZero K] {b : F[G]} (hb : Ring.IsBlockIdempotent b) :
    (brauerBlockKernel b).map (QuotientGroup.mk' (ordinaryBlockKernel hπ_surj hπ_ker b)) =
      Subgroup.pCore p (G ⧸ ordinaryBlockKernel hπ_surj hπ_ker b) := by
  rw [map_brauerBlockKernel_eq_piCore (K := K) hπ_surj hπ_ker hb,
    Subgroup.piCore_singleton_eq_pCore]

/-- **Brauer's Block Kernel Quotient Theorem (`comap` form)** for block idempotents. -/
theorem brauerBlockKernel_eq_comap_piCore [CharZero K] {b : F[G]} (hb : Ring.IsBlockIdempotent b) :
    brauerBlockKernel b =
      (Subgroup.piCore {p} (G ⧸ ordinaryBlockKernel hπ_surj hπ_ker b)).comap
        (QuotientGroup.mk' (ordinaryBlockKernel hπ_surj hπ_ker b)) :=
  brauerBlockKernel_eq_comap_piCore_of_mem_centralIdempotents (K := K) hπ_surj hπ_ker
    hb.mem_centralIdempotents

/-- **Brauer's Block Kernel Quotient Theorem (`comap` form with `Subgroup.pCore`)**. -/
theorem brauerBlockKernel_eq_comap_pCore [CharZero K] {b : F[G]} (hb : Ring.IsBlockIdempotent b) :
    brauerBlockKernel b =
      (Subgroup.pCore p (G ⧸ ordinaryBlockKernel hπ_surj hπ_ker b)).comap
        (QuotientGroup.mk' (ordinaryBlockKernel hπ_surj hπ_ker b)) := by
  rw [brauerBlockKernel_eq_comap_piCore (K := K) hπ_surj hπ_ker hb,
    Subgroup.piCore_singleton_eq_pCore]

end PModularSystem

end BrauerBlockKernelQuotient

/-! ### 3. Central-Norm Idempotents and Corner Algebra Equivalences -/

section NormCentralIdempotent

variable {F : Type u} {G : Type v} [Field F] [Group G] [Finite G]

/-- Central norm idempotent $e_N = |N|^{-1} \sum_{x \in N} x \in F[G]$ of $N \le G$. -/
noncomputable def normCentralIdempotent (N : Subgroup G) : F[G] :=
  let _ := Fintype.ofFinite N
  (Nat.card N : F)⁻¹ • ∑ x : N, single (x : G) (1 : F)

/-- Definitional formula for `MonoidAlgebra.normCentralIdempotent`. -/
theorem normCentralIdempotent_def (N : Subgroup G) [Fintype N] :
    normCentralIdempotent (F := F) N =
      (Nat.card N : F)⁻¹ • ∑ x : N, single (x : G) (1 : F) := by
  rw [normCentralIdempotent]; congr!

/-- The central norm idempotent of the trivial subgroup `⊥` is `1`. -/
@[simp, grind =]
theorem normCentralIdempotent_bot :
    normCentralIdempotent (F := F) (⊥ : Subgroup G) = 1 := by
  let _ := Fintype.ofFinite (⊥ : Subgroup G)
  rw [normCentralIdempotent_def, Subgroup.card_bot, Nat.cast_one, inv_one, one_smul,
    Finset.univ_unique, Finset.sum_singleton]
  exact one_def.symm

/-- Left multiplication by `single x 1` for `x ∈ N` fixes `normCentralIdempotent N`. -/
theorem single_mul_normCentralIdempotent {N : Subgroup G} {x : G} (hx : x ∈ N) :
    single x (1 : F) * normCentralIdempotent (F := F) N = normCentralIdempotent (F := F) N := by
  let _ := Fintype.ofFinite N
  rw [normCentralIdempotent_def, Algebra.mul_smul_comm]; congr 1
  rw [Finset.mul_sum]
  have h1 : ∀ m : N, single x (1 : F) * single (m : G) (1 : F) =
      single ((⟨x, hx⟩ * m : N) : G) (1 : F) := fun m ↦ by rw [single_mul_single, one_mul]; rfl
  simp_rw [h1]
  exact Equiv.sum_comp (Equiv.mulLeft (⟨x, hx⟩ : N)) fun m ↦ single (m : G) (1 : F)

section CharP

variable {p : ℕ} [CharP F p]

/-- When `p ∤ Nat.card N`, `normCentralIdempotent N` is an idempotent of `F[G]`. -/
theorem isIdempotentElem_normCentralIdempotent {N : Subgroup G} (hcop : ¬ p ∣ Nat.card N) :
    IsIdempotentElem (normCentralIdempotent (F := F) N) := by
  let _ := Fintype.ofFinite N
  have hcard_ne : (Nat.card N : F) ≠ 0 :=
    fun h0 ↦ hcop ((CharP.cast_eq_zero_iff F p (Nat.card N)).mp h0)
  have hsum : (∑ m : N, single (m : G) (1 : F)) * normCentralIdempotent (F := F) N =
      (Fintype.card N) • normCentralIdempotent (F := F) N := by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun m _ ↦ single_mul_normCentralIdempotent m.property,
      Finset.sum_const, Finset.card_univ]
  change normCentralIdempotent (F := F) N * normCentralIdempotent (F := F) N = _
  calc normCentralIdempotent (F := F) N * normCentralIdempotent (F := F) N
      = (Nat.card N : F)⁻¹ • ((∑ m : N, single (m : G) (1 : F)) *
          normCentralIdempotent (F := F) N) := by
        rw [← Algebra.smul_mul_assoc, ← normCentralIdempotent_def]
    _ = normCentralIdempotent (F := F) N := by
        rw [hsum, ← Nat.cast_smul_eq_nsmul F, ← Nat.card_eq_fintype_card, smul_smul,
          inv_mul_cancel₀ hcard_ne, one_smul]

/-- When `N` is normal in `G` and `p ∤ Nat.card N`, `normCentralIdempotent N` lies in
`TauCeti.centralIdempotents F[G]` and has augmentation `1`. -/
theorem normCentralIdempotent_mem_centralIdempotents_and_augmentation {N : Subgroup G}
    [hNn : N.Normal] (hcop : ¬ p ∣ Nat.card N) :
    normCentralIdempotent (F := F) N ∈ TauCeti.centralIdempotents F[G] ∧
      MonoidAlgebra.augmentation F G (normCentralIdempotent (F := F) N) = 1 := by
  let _ := Fintype.ofFinite N
  have hcard_ne : (Nat.card N : F) ≠ 0 :=
    fun h0 ↦ hcop ((CharP.cast_eq_zero_iff F p (Nat.card N)).mp h0)
  have hcent : normCentralIdempotent (F := F) N ∈ Subring.center F[G] := by
    rw [Subring.mem_center_iff]; intro z
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => rw [add_mul, mul_add, hu, hv]
    | single g c =>
      rw [normCentralIdempotent_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; congr 1
      rw [Finset.mul_sum, Finset.sum_mul]
      simp only [single_mul_single, mul_one, one_mul]
      let conjN : N ≃ N :=
        { toFun := fun m ↦ ⟨g * m.val * g⁻¹, hNn.conj_mem m.val m.property g⟩
          invFun := fun m ↦ ⟨g⁻¹ * m.val * g, hNn.conj_mem' m.val m.property g⟩
          left_inv := fun m ↦ Subtype.ext (by group)
          right_inv := fun m ↦ Subtype.ext (by group) }
      exact (Finset.sum_congr rfl fun m _ ↦ by
        change single (g * m.val) c =
            single (g * m.val * g⁻¹ * g) c; rw [inv_mul_cancel_right]).trans
        (Equiv.sum_comp conjN fun m ↦ single ((m : G) * g) c)
  have haug : MonoidAlgebra.augmentation F G (normCentralIdempotent (F := F) N) = 1 := by
    rw [normCentralIdempotent_def, Algebra.smul_def, map_mul, map_sum,
      Algebra.algebraMap_eq_smul_one, one_def, smul_single, smul_eq_mul, mul_one,
      MonoidAlgebra.augmentation_single]
    simp only [MonoidAlgebra.augmentation_single, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard_ne]
  exact ⟨TauCeti.mem_centralIdempotents.mpr ⟨isIdempotentElem_normCentralIdempotent hcop, hcent⟩,
    haug⟩

/-- Under quotient projection `G →* G ⧸ N` for normal `N` with `p ∤ Nat.card N`,
`normCentralIdempotent N` maps to `1 : F[G ⧸ N]`. -/
theorem mapDomainAlgHom_normCentralIdempotent {N : Subgroup G} [N.Normal]
    (hcop : ¬ p ∣ Nat.card N) :
    mapDomainAlgHom F F (QuotientGroup.mk' N) (normCentralIdempotent (F := F) N) = 1 := by
  let _ := Fintype.ofFinite N
  have hcard_ne : (Nat.card N : F) ≠ 0 :=
    fun h0 ↦ hcop ((CharP.cast_eq_zero_iff F p (Nat.card N)).mp h0)
  rw [normCentralIdempotent_def, map_smul, map_sum]
  have h1 : ∀ x : N, mapDomainAlgHom F F (QuotientGroup.mk' N) (single (x : G) (1 : F)) = 1 :=
    fun x ↦ by
      change mapDomain (QuotientGroup.mk' N) (single (x : G) (1 : F)) = 1
      rw [mapDomain_single, QuotientGroup.mk'_apply,
          (QuotientGroup.eq_one_iff _).mpr x.property, one_def]
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul F,
    smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]

/-- Any `a : F[G]` fixed on the left by `normCentralIdempotent N` (`N.Normal`, `p ∤ Nat.card N`)
whose image in `F[G ⧸ N]` vanishes is zero. -/
theorem eq_zero_of_mul_normCentralIdempotent_of_mapDomainAlgHom_eq_zero {N : Subgroup G}
    [N.Normal] (hcop : ¬ p ∣ Nat.card N) {a : F[G]}
    (ha : normCentralIdempotent (F := F) N * a = a)
    (hmap : mapDomainAlgHom F F (QuotientGroup.mk' N) a = 0) :
    a = 0 := by
  obtain ⟨heN_cent, -⟩ :=
    normCentralIdempotent_mem_centralIdempotents_and_augmentation (F := F) (N := N) hcop
  let s : G ⧸ N → G := Function.surjInv (QuotientGroup.mk'_surjective N)
  let L : F[G ⧸ N] →ₗ[F] F[G] :=
    (MonoidAlgebra.basis (G ⧸ N) F).constr F
      (fun q ↦ single (s q) (1 : F) * normCentralIdempotent (F := F) N)
  have hLs : ∀ (q : G ⧸ N) (c : F),
      L (single q c) = c • (single (s q) (1 : F) * normCentralIdempotent (F := F) N) :=
    fun q c ↦ by
      have hb : single q c = c • MonoidAlgebra.basis (G ⧸ N) F q := by
        simp [MonoidAlgebra.basis_apply]
      rw [hb, map_smul, (MonoidAlgebra.basis (G ⧸ N) F).constr_basis]
  have hL : ∀ x : F[G],
      L (mapDomainAlgHom F F (QuotientGroup.mk' N) x) = normCentralIdempotent (F := F) N * x := by
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, mul_add, hu, hv]
    | single g c =>
      let q := QuotientGroup.mk' N g
      have hsq : QuotientGroup.mk' N (s q) = q :=
        Function.surjInv_eq (QuotientGroup.mk'_surjective N) q
      have hmem : (s q)⁻¹ * g ∈ N := (QuotientGroup.eq_one_iff _).mp <| by
        change QuotientGroup.mk' N ((s q)⁻¹ * g) = 1
        rw [map_mul, map_inv, hsq, inv_mul_cancel]
      change L (mapDomain (QuotientGroup.mk' N) (single g c)) = _
      rw [mapDomain_single, hLs q c,
        TauCeti.mul_comm_of_mem_centralIdempotents heN_cent (single g c)]
      have hsg : single g c = c • (single (s q) (1 : F) * single ((s q)⁻¹ * g) (1 : F)) := by
        rw [single_mul_single, one_mul, mul_inv_cancel_left, smul_single, smul_eq_mul, mul_one]
      rw [hsg, Algebra.smul_mul_assoc, mul_assoc, single_mul_normCentralIdempotent hmem]
  rw [← ha, ← hL a, hmap, map_zero]

/-- **Corner Algebra Equivalence $e_N F[G] e_N \simeq_F F[G / N]$**: for any normal subgroup
$N \trianglelefteq G$ with $p \nmid |N|$, quotient projection induces an `F`-algebra equivalence
from the corner algebra of `normCentralIdempotent N` onto `F[G ⧸ N]`. -/
noncomputable def normCentralIdempotentCornerAlgEquiv (N : Subgroup G) [N.Normal]
    (hcop : ¬ p ∣ Nat.card N) :
    (isIdempotentElem_normCentralIdempotent (F := F) hcop).Corner ≃ₐ[F] F[G ⧸ N] := by
  let heN := isIdempotentElem_normCentralIdempotent (F := F) hcop
  let π : F[G] →ₐ[F] F[G ⧸ N] := mapDomainAlgHom F F (QuotientGroup.mk' N)
  let toFunHom : heN.Corner →ₐ[F] F[G ⧸ N] :=
    { toFun := fun u ↦ π u.val
      map_one' := mapDomainAlgHom_normCentralIdempotent hcop
      map_mul' := fun u v ↦ map_mul π u.val v.val
      map_zero' := map_zero π
      map_add' := fun u v ↦ map_add π u.val v.val
      commutes' := fun r ↦ by
        rw [IsIdempotentElem.Corner.val_algebraMap, map_smul,
          mapDomainAlgHom_normCentralIdempotent hcop, Algebra.algebraMap_eq_smul_one] }
  refine AlgEquiv.ofBijective toFunHom ⟨fun u v huv ↦ Subtype.ext ?_, fun y ↦ ?_⟩
  · have hsub : normCentralIdempotent (F := F) N * (u.val - v.val) = u.val - v.val := by
      rw [mul_sub, heN.mul_corner_val u, heN.mul_corner_val v]
    have h0 : π (u.val - v.val) = 0 := by rw [map_sub, show π u.val = π v.val from huv, sub_self]
    exact sub_eq_zero.mp
      (eq_zero_of_mul_normCentralIdempotent_of_mapDomainAlgHom_eq_zero hcop hsub h0)
  · have hπ_surj : ∃ x : F[G], π x = y := by
      induction y using MonoidAlgebra.induction_linear with
      | zero => exact ⟨0, map_zero π⟩
      | add u v hu hv =>
        obtain ⟨u', rfl⟩ := hu; obtain ⟨v', rfl⟩ := hv; exact ⟨u' + v', map_add π u' v'⟩
      | single q c =>
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
        exact ⟨single g c, mapDomain_single⟩
    obtain ⟨x, rfl⟩ := hπ_surj
    refine ⟨heN.compress x, ?_⟩
    change π (heN.compress x).val = π x
    rw [heN.val_compress, map_mul, map_mul, mapDomainAlgHom_normCentralIdempotent hcop, one_mul,
      mul_one]

/-- `normCentralIdempotentCornerAlgEquiv` acts by quotient projection `mapDomainAlgHom` on the
ambient group algebra element. -/
@[simp, grind =]
theorem normCentralIdempotentCornerAlgEquiv_apply (N : Subgroup G) [N.Normal]
    (hcop : ¬ p ∣ Nat.card N)
    (u : (isIdempotentElem_normCentralIdempotent (F := F) hcop).Corner) :
    normCentralIdempotentCornerAlgEquiv (F := F) N hcop u =
      mapDomainAlgHom F F (QuotientGroup.mk' N) u.val := (rfl)

/-- The inverse of `normCentralIdempotentCornerAlgEquiv` sends `mapDomain QuotientGroup.mk x` for
any `x : F[G]` to its corner compression `compress x`. -/
@[simp, grind =]
theorem normCentralIdempotentCornerAlgEquiv_symm_mapDomain (N : Subgroup G) [N.Normal]
    (hcop : ¬ p ∣ Nat.card N) (x : F[G]) :
    (normCentralIdempotentCornerAlgEquiv (F := F) N hcop).symm
        (mapDomain (QuotientGroup.mk (s := N)) x) =
      (isIdempotentElem_normCentralIdempotent (F := F) hcop).compress x := by
  apply (normCentralIdempotentCornerAlgEquiv (F := F) N hcop).injective
  rw [AlgEquiv.apply_symm_apply, normCentralIdempotentCornerAlgEquiv_apply,
    IsIdempotentElem.val_compress, map_mul, map_mul, mapDomainAlgHom_normCentralIdempotent hcop,
    one_mul, mul_one, mapDomainAlgHom_apply, QuotientGroup.coe_mk']

end CharP

end NormCentralIdempotent

/-! ### 4. `[Nontrivial]` Separation Witness on $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ -/

section Witnesses

/-- **`[Nontrivial]` separation witness on $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$**: on
the nontrivial cyclic group of order `2`, the global modular kernel `brauerBlockKernel 1` is `⊤` in
characteristic `2` and `⊥` in characteristic `3`, while in characteristic `3` the central norm
idempotent `normCentralIdempotent N` separates `N = ⊥` (`= 1`) from `N = ⊤` (`≠ 1`, central
idempotent of augmentation `1`). -/
theorem brauerBlockKernel_and_normCentralIdempotent_cyclicTwo_witness :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      brauerBlockKernel (1 : (ZMod 2)[Multiplicative (ZMod 2)]) = ⊤ ∧
      brauerBlockKernel (1 : (ZMod 3)[Multiplicative (ZMod 2)]) = ⊥ ∧
      normCentralIdempotent (F := ZMod 3) (⊥ : Subgroup (Multiplicative (ZMod 2))) = 1 ∧
      normCentralIdempotent (F := ZMod 3) (⊤ : Subgroup (Multiplicative (ZMod 2))) ∈
        TauCeti.centralIdempotents ((ZMod 3)[Multiplicative (ZMod 2)]) ∧
      normCentralIdempotent (F := ZMod 3) (⊤ : Subgroup (Multiplicative (ZMod 2))) ≠ 1 := by
  let g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hg₁_ne : (1 : Multiplicative (ZMod 2)) ≠ g₁ :=
    fun h ↦ zero_ne_one (α := ZMod 2) (congrArg Multiplicative.toAdd h)
  have hcardG : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hcard2 : Nat.card (⊤ : Subgroup (Multiplicative (ZMod 2))) = 2 :=
    (Subgroup.card_top (G := Multiplicative (ZMod 2))).trans hcardG
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp2 : brauerBlockKernel (1 : (ZMod 2)[Multiplicative (ZMod 2)]) = ⊤ := by
    rw [brauerBlockKernel_one_eq_pCore, eq_top_iff]
    exact Subgroup.le_pCore_of_normal_of_isPGroup
      (IsPGroup.of_card (p := 2) (n := 1) (hcard2.trans (pow_one 2).symm))
  have hp3 : brauerBlockKernel (1 : (ZMod 3)[Multiplicative (ZMod 2)]) = ⊥ := by
    rw [brauerBlockKernel_one_eq_pCore]; refine eq_bot_iff.mpr fun x hx ↦ ?_
    obtain ⟨k, hk⟩ := Subgroup.isPGroup_pCore 3 (Multiplicative (ZMod 2)) ⟨x, hx⟩
    have hx3 : orderOf x ∣ 3 ^ k := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hk)
    have hx2 : orderOf x ∣ 2 := by have hd := orderOf_dvd_natCard x; rwa [hcardG] at hd
    have hcop_23 : Nat.Coprime 2 (3 ^ k) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      fun h ↦ absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h) (by norm_num)
    exact Subgroup.mem_bot.mpr
      (orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop_23.gcd_eq_one ▸ Nat.dvd_gcd hx2 hx3)))
  have hcop : ¬ 3 ∣ Nat.card (⊤ : Subgroup (Multiplicative (ZMod 2))) := by rw [hcard2]; norm_num
  have hcent := (normCentralIdempotent_mem_centralIdempotents_and_augmentation
    (F := ZMod 3) (N := (⊤ : Subgroup (Multiplicative (ZMod 2)))) hcop).1
  have hne1 : normCentralIdempotent (F := ZMod 3) (⊤ : Subgroup (Multiplicative (ZMod 2))) ≠ 1 :=
    fun h1 ↦ hg₁_ne <| single_left_injective (one_ne_zero (α := ZMod 3)) <| by
      dsimp only
      rw [← one_def, ← h1, ← single_mul_normCentralIdempotent (x := g₁) (Subgroup.mem_top g₁), h1,
        mul_one]
  exact ⟨⟨1, g₁, hg₁_ne⟩, hp2, hp3, normCentralIdempotent_bot, hcent, hne1⟩
end Witnesses
end MonoidAlgebra
end
