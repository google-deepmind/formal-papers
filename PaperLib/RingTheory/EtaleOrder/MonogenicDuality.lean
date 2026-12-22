module

public import PaperLib.RingTheory.EtaleOrder.Conductor
public import PaperLib.RingTheory.EtaleOrder.ProductOrderDuality
public import Mathlib.RingTheory.PowerBasis

import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.LinearAlgebra.BilinearForm.Dual.Lattice

/-!
# Monogenic Self-Duality and Conductor Scaling in Local Étale Products

For a nonarchimedean local field $K$ with valuation ring $\mathcal{O}_K$ and residue cardinality
$q = |\kappa_K|$, and a nonempty finite family $(L_i)_{i \in \iota}$ of local field extensions of
$K$ with compatible valuations, this module constructs the power bases and top-coordinate linear
functional $\lambda$ of any monogenic order $\Lambda = \mathcal{O}_K[\Delta] \subseteq
\mathcal{O}_L$ spanning $\prod_i L_i$, proves self-duality $\Lambda^{\vee_\lambda} = \Lambda$ and
conductor duality $\mathcal{O}_L^{\vee_\lambda} = \mathfrak{f}(\Lambda, \mathcal{O}_L)$, derives the
index equalities $[\Lambda : \mathfrak{f}] = [\mathcal{O}_L : \Lambda] = q^n$ and $[\mathcal{O}_L :
\mathfrak{f}] = q^{2 n}$, and establishes rescaled conductor self-duality identifying
$\zeta_{\Lambda, \check{\Lambda}}(s) = \zeta_\Lambda(s)$.

## Main declarations

- `EtaleOrder.monogenicPowerBasisK`, `EtaleOrder.monogenicPowerBasisOrder`,
  `EtaleOrder.topPowerCoord`: $K$- and $\mathcal{O}_K$-power bases of $\mathcal{O}_K[\Delta]$ and
  the top power-basis coordinate functional $\lambda$.
- `EtaleOrder.nondegenerate_mulBilinForm_topPowerCoord`,
  `EtaleOrder.dualSubmodule_topPowerCoord_adjoin`,
  `EtaleOrder.dualSubmodule_topPowerCoord_prodIntegerOrder`: nondegeneracy of $(x, y) \mapsto
  \lambda(x y)$, self-duality of $\mathcal{O}_K[\Delta]$, and conductor duality of $\mathcal{O}_L$.
- `EtaleOrder.existsUnique_monogenic_index_pow`,
  `EtaleOrder.natCard_quotient_conductorSubmodule_eq_index`,
  `EtaleOrder.natCard_prodIntegerOrder_quotient_conductorSubmodule`: $q$-power and conductor index
  identities.
- `EtaleOrder.exists_unit_conductor_and_rescaled_self_dual`: principal conductor generator $c \in
  (\prod_i L_i)^\times \cap \mathcal{O}_L$, rescaled self-duality of $\mathcal{O}_L$ and each
  $\mathcal{O}_{L_i}$, and $\zeta_{\Lambda, \check{\Lambda}}(s) = \zeta_\Lambda(s)$.

## Source correspondence

- `sec:md-monogenic-duality`: module overview of monogenic self-duality and conductor scaling.
- `def:md-top-power-coord`: `EtaleOrder.monogenicPowerBasisK`,
  `EtaleOrder.monogenicPowerBasisK_dim`, `EtaleOrder.monogenicPowerBasisK_gen`,
  `EtaleOrder.monogenicPowerBasisOrder`, `EtaleOrder.topPowerCoord`,
  `EtaleOrder.topPowerCoord_def`.
- `lem:md-self-dual-and-conductor`: `EtaleOrder.toSubmodule_adjoin_eq_span_pow`,
  `EtaleOrder.nondegenerate_mulBilinForm_topPowerCoord`,
  `EtaleOrder.dualSubmodule_topPowerCoord_adjoin`,
  `EtaleOrder.dualSubmodule_topPowerCoord_prodIntegerOrder`,
  `EtaleOrder.map_conductorIdeal_comap_eq_conductorSubmodule`,
  `EtaleOrder.existsUnique_monogenic_index_pow`,
  `EtaleOrder.natCard_quotient_conductorSubmodule_eq_index`,
  `EtaleOrder.natCard_prodIntegerOrder_quotient_conductorSubmodule`.
- `prop:md-rescaled-self-dual-zeta`: `EtaleOrder.exists_unit_conductor_and_rescaled_self_dual`,
  `EtaleOrder.natCard_quotient_adjoin_zero_padic_three`.

## References

* Malors Espinosa, *Zeta Functions of Certain Quadratic Orders*, arXiv:2402.08007 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open ValuativeRel IsLocalRing Polynomial
open scoped BigOperators Pointwise

local instance instValuativeExtensionSelfMD (A : Type*) [CommSemiring A] [ValuativeRel A] :
    ValuativeExtension A A where
  vle_iff_vle := Iff.rfl

namespace EtaleOrder

section ConductorBridge

variable {ι : Type*} {K : Type*} [Field K] [ValuativeRel K]
variable {L : ι → Type*} [∀ i, Field (L i)] [∀ i, ValuativeRel (L i)]
  [∀ i, Algebra K (L i)] [∀ i, ValuativeExtension K (L i)]

/-- Bridge identifying `Subalgebra.conductorSubmodule` with the image of `Subalgebra.conductorIdeal`
for any $\mathcal{O}_K$-subalgebra $\Lambda \le \mathcal{O}_L$. -/
theorem map_conductorIdeal_comap_eq_conductorSubmodule
    {Λ : Subalgebra 𝒪[K] (∀ i, L i)} (hΛ : Λ ≤ prodIntegerOrder K L) :
    ((Λ.comap (prodIntegerOrder K L).val).conductorIdeal.restrictScalars 𝒪[K]).map
        (prodIntegerOrder K L).toSubmodule.subtype =
      Λ.conductorSubmodule (prodIntegerOrder K L) := by
  ext x
  simp only [Submodule.mem_map, Submodule.restrictScalars_mem, Subalgebra.mem_conductorIdeal_iff,
    Submodule.subtype_apply, Subalgebra.mem_conductorSubmodule_iff]
  exact ⟨fun ⟨a, ha, hax⟩ y hy ↦ hax ▸ ha ⟨y, hy⟩, fun hx ↦
    ⟨⟨x, hΛ (by simpa using hx 1 (prodIntegerOrder K L).one_mem)⟩,
      fun b ↦ hx b.val b.property, rfl⟩⟩

end ConductorBridge

section MonogenicSelfDuality

variable {ι : Type*} [Finite ι]
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable {L : ι → Type*} [∀ i, Field (L i)] [∀ i, ValuativeRel (L i)]
  [∀ i, TopologicalSpace (L i)] [∀ i, IsNonarchimedeanLocalField (L i)]
  [∀ i, Algebra K (L i)] [∀ i, ValuativeExtension K (L i)]

local instance instModuleFiniteKLMD (i : ι) : Module.Finite K (L i) :=
  TauCeti.finite_of_valuativeExtension K (L i)

/-- For $\Delta \in \mathcal{O}_L$, the underlying $\mathcal{O}_K$-submodule of
$\mathcal{O}_K[\Delta]$ is spanned by $1, \Delta, \dots, \Delta^{N - 1}$ where
$N = \dim_K (\prod_i L_i)$. -/
theorem toSubmodule_adjoin_eq_span_pow {Δ : ∀ i, L i} (hΔ : Δ ∈ prodIntegerOrder K L) :
    (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i))).toSubmodule =
      Submodule.span 𝒪[K]
        (Set.range fun j : Fin (Module.finrank K (∀ i, L i)) ↦ Δ ^ (j : ℕ)) := by
  set N := Module.finrank K (∀ i, L i)
  refine le_antisymm (fun y hy ↦ ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨g, rfl⟩ := Algebra.adjoin_singleton_eq_range_aeval 𝒪[K] Δ ▸ hy
    let δ : prodIntegerOrder K L := ⟨Δ, hΔ⟩
    let μ := Algebra.lmul 𝒪[K] (prodIntegerOrder K L) δ
    let f : 𝒪[K][X] := μ.charpoly
    have hf_mon : f.Monic := μ.charpoly_monic
    have hf_deg : f.natDegree = N := by
      rw [LinearMap.charpoly_natDegree, finrank_prodIntegerOrder K L]
    have hf_eval : Polynomial.aeval Δ f = 0 := by
      have h0 : Polynomial.aeval δ f = 0 := by
        simpa using congrArg (fun φ : Module.End 𝒪[K] (prodIntegerOrder K L) ↦ φ 1)
          ((Polynomial.aeval_algHom_apply (Algebra.lmul 𝒪[K] (prodIntegerOrder K L)) δ f).symm.trans
            μ.aeval_self_charpoly)
      rw [show Δ = (prodIntegerOrder K L).val δ from rfl,
        Polynomial.aeval_algHom_apply (prodIntegerOrder K L).val δ f, h0, map_zero]
    have hy_eq : Polynomial.aeval Δ g = Polynomial.aeval Δ (g %ₘ f) := by
      conv_lhs => rw [← Polynomial.modByMonic_add_div g f]; simp [hf_eval]
    have hr_deg : (g %ₘ f).degree < (N : WithBot ℕ) := by
      rw [← hf_deg, ← Polynomial.degree_eq_natDegree hf_mon.ne_zero]
      exact Polynomial.degree_modByMonic_lt g hf_mon
    exact PowerBasis.mem_span_pow'.mpr ⟨g %ₘ f, hr_deg, hy_eq⟩
  · rintro _ ⟨j, rfl⟩; exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton 𝒪[K] Δ) j

/-- Canonical $K$-power basis $1, \Delta, \dots, \Delta^{N - 1}$ of $\prod_i L_i$ attached to a
monogenic order $\mathcal{O}_K[\Delta] \subseteq \mathcal{O}_L$ spanning $\prod_i L_i$. -/
noncomputable def monogenicPowerBasisK {Δ : ∀ i, L i} (hΔ : Δ ∈ prodIntegerOrder K L)
    (hspan : Submodule.span K (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)) : Set (∀ i, L i)) = ⊤) :
    PowerBasis K (∀ i, L i) where
  gen := Δ
  dim := Module.finrank K (∀ i, L i)
  basis := basisOfTopLeSpanOfCardEqFinrank
    (fun j : Fin (Module.finrank K (∀ i, L i)) ↦ Δ ^ (j : ℕ))
    (by
      rw [← Submodule.span_span_of_tower 𝒪[K], ← toSubmodule_adjoin_eq_span_pow hΔ]
      exact hspan.ge)
    (Fintype.card_fin _)
  basis_eq_pow _ := by rw [coe_basisOfTopLeSpanOfCardEqFinrank]

@[simp, grind =]
theorem monogenicPowerBasisK_dim {Δ : ∀ i, L i} (hΔ : Δ ∈ prodIntegerOrder K L)
    (hspan : Submodule.span K (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)) : Set (∀ i, L i)) = ⊤) :
    (monogenicPowerBasisK hΔ hspan).dim = Module.finrank K (∀ i, L i) := rfl

@[simp, grind =]
theorem monogenicPowerBasisK_gen {Δ : ∀ i, L i} (hΔ : Δ ∈ prodIntegerOrder K L)
    (hspan : Submodule.span K (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)) : Set (∀ i, L i)) = ⊤) :
    (monogenicPowerBasisK hΔ hspan).gen = Δ := rfl

/-- Canonical $\mathcal{O}_K$-power basis $1, \Delta, \dots, \Delta^{N - 1}$ of
$\mathcal{O}_K[\Delta]$. -/
noncomputable def monogenicPowerBasisOrder {Δ : ∀ i, L i} (hΔ : Δ ∈ prodIntegerOrder K L)
    (hspan : Submodule.span K (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)) : Set (∀ i, L i)) = ⊤) :
    PowerBasis 𝒪[K] (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i))) where
  gen := ⟨Δ, Algebra.self_mem_adjoin_singleton 𝒪[K] Δ⟩
  dim := Module.finrank K (∀ i, L i)
  basis := Module.Basis.mk
    (v := fun j : Fin (Module.finrank K (∀ i, L i)) ↦
      (⟨Δ, Algebra.self_mem_adjoin_singleton 𝒪[K] Δ⟩ :
        Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i))) ^ (j : ℕ))
    (by
      let pbK := monogenicPowerBasisK hΔ hspan
      have hli0 := pbK.basis.linearIndependent.restrict_scalars' 𝒪[K]
      have hfn : (pbK.basis : Fin (Module.finrank K (∀ i, L i)) → ∀ i, L i) =
          fun j : Fin (Module.finrank K (∀ i, L i)) ↦ Δ ^ (j : ℕ) :=
        funext fun j ↦ pbK.basis_eq_pow j
      have hliV : LinearIndependent 𝒪[K]
          (fun j : Fin (Module.finrank K (∀ i, L i)) ↦ Δ ^ (j : ℕ)) := hfn ▸ hli0
      exact hliV.of_comp
        (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i))).toSubmodule.subtype)
    (fun x _ ↦ by
      have hx := x.property
      rw [← Subalgebra.mem_toSubmodule, toSubmodule_adjoin_eq_span_pow hΔ,
        Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨c, hc⟩ := hx
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨c, Subtype.ext ?_⟩
      let sub := (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i))).toSubmodule.subtype
      exact (map_sum sub _ _).trans ((Finset.sum_congr rfl fun i _ ↦ sub.map_smul (c i) _).trans
        hc))
  basis_eq_pow j := Module.Basis.mk_apply _ _ j

private lemma isLattice_adjoin {Δ : ∀ i, L i} (hΔ : Δ ∈ prodIntegerOrder K L)
    (hspan : Submodule.span K (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)) : Set (∀ i, L i)) = ⊤) :
    (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i))).toSubmodule.IsFullLattice K where
  __ := Submodule.IsLattice.of_fg K <| by
    rw [toSubmodule_adjoin_eq_span_pow hΔ]; exact Submodule.fg_span (Set.finite_range _)
  span_eq_top := hspan

/-- Unique $q$-power and $\mathcal{O}_K$-length characterization of the index
$[\mathcal{O}_L : \Lambda] = q^n$. -/
theorem existsUnique_monogenic_index_pow {Δ : ∀ i, L i} (hΔ : Δ ∈ prodIntegerOrder K L)
    (hspan : Submodule.span K (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)) : Set (∀ i, L i)) = ⊤) :
    ∃! n : ℕ,
      Nat.card (prodIntegerOrder K L ⧸
          (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i))).toSubmodule.submoduleOf
            (prodIntegerOrder K L).toSubmodule) = (Nat.card 𝓀[K]) ^ n ∧
      Module.length 𝒪[K] (prodIntegerOrder K L ⧸
          (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i))).toSubmodule.submoduleOf
            (prodIntegerOrder K L).toSubmodule) = n := by
  let _ := isLattice_adjoin hΔ hspan
  exact existsUnique_natCard_quotient_eq_pow_length
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hΔ))

variable [Nonempty ι]

/-- The top power-basis coordinate functional $\lambda \colon \prod_i L_i \to K$ sending
$\sum_{j = 0}^{N - 1} c_j \Delta^j$ to $c_{N - 1}$. -/
noncomputable def topPowerCoord {Δ : ∀ i, L i} (hΔ : Δ ∈ prodIntegerOrder K L)
    (hspan : Submodule.span K (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)) : Set (∀ i, L i)) = ⊤) :
    (∀ i, L i) →ₗ[K] K :=
  (monogenicPowerBasisK hΔ hspan).basis.coord
    ⟨Module.finrank K (∀ i, L i) - 1,
      (monogenicPowerBasisK_dim hΔ hspan).symm ▸ Nat.sub_lt (finrank_pi_pos K L) zero_lt_one⟩

/-- Explicit definition of `EtaleOrder.topPowerCoord`. -/
theorem topPowerCoord_def {Δ : ∀ i, L i} (hΔ : Δ ∈ prodIntegerOrder K L)
    (hspan : Submodule.span K (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)) : Set (∀ i, L i)) = ⊤) :
    topPowerCoord hΔ hspan =
      (monogenicPowerBasisK hΔ hspan).basis.coord
        ⟨Module.finrank K (∀ i, L i) - 1,
          (monogenicPowerBasisK_dim hΔ hspan).symm ▸
            Nat.sub_lt (finrank_pi_pos K L) zero_lt_one⟩ := rfl

private lemma topPowerCoord_pow_lt {Δ : ∀ i, L i} (hΔ : Δ ∈ prodIntegerOrder K L)
    (hspan : Submodule.span K (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)) : Set (∀ i, L i)) = ⊤)
    {k : ℕ} (hk : k < Module.finrank K (∀ i, L i) - 1) :
    topPowerCoord hΔ hspan (Δ ^ k) = 0 := by
  have hdim := monogenicPowerBasisK_dim hΔ hspan
  have hk_lt : k < (monogenicPowerBasisK hΔ hspan).dim := by omega
  have hpow : (monogenicPowerBasisK hΔ hspan).basis ⟨k, hk_lt⟩ = Δ ^ k :=
    ((monogenicPowerBasisK hΔ hspan).basis_eq_pow ⟨k, hk_lt⟩).trans rfl
  rw [topPowerCoord_def, ← hpow, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_of_ne]
  intro heq
  have hv : k = Module.finrank K (∀ i, L i) - 1 := (congrArg Fin.val heq).symm
  omega

private lemma topPowerCoord_pow_top {Δ : ∀ i, L i} (hΔ : Δ ∈ prodIntegerOrder K L)
    (hspan : Submodule.span K (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)) : Set (∀ i, L i)) = ⊤) :
    topPowerCoord hΔ hspan (Δ ^ (Module.finrank K (∀ i, L i) - 1)) = 1 := by
  let topIdx : Fin (monogenicPowerBasisK hΔ hspan).dim :=
    ⟨Module.finrank K (∀ i, L i) - 1,
      (monogenicPowerBasisK_dim hΔ hspan).symm ▸ Nat.sub_lt (finrank_pi_pos K L) zero_lt_one⟩
  have hpow : (monogenicPowerBasisK hΔ hspan).basis topIdx =
      Δ ^ (Module.finrank K (∀ i, L i) - 1) :=
    ((monogenicPowerBasisK hΔ hspan).basis_eq_pow topIdx).trans rfl
  rw [topPowerCoord_def, ← hpow, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same]

/-- The symmetric $K$-bilinear form attached to `topPowerCoord` is nondegenerate. -/
theorem nondegenerate_mulBilinForm_topPowerCoord {Δ : ∀ i, L i} (hΔ : Δ ∈ prodIntegerOrder K L)
    (hspan : Submodule.span K (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)) : Set (∀ i, L i)) = ⊤) :
    (topPowerCoord hΔ hspan).mulBilinForm.Nondegenerate := by
  classical
  let pb := monogenicPowerBasisK hΔ hspan
  have hdim : pb.dim = Module.finrank K (∀ i, L i) := rfl
  have hgen : pb.gen = Δ := rfl
  have hN : 0 < Module.finrank K (∀ i, L i) := finrank_pi_pos K L
  have hleft : (topPowerCoord hΔ hspan).mulBilinForm.SeparatingLeft := fun x hx ↦ by
    by_contra hx0
    set S := Finset.univ.filter fun j : Fin pb.dim ↦ pb.basis.repr x j ≠ 0
    have hS_ne : S.Nonempty := by
      by_contra hS0; apply hx0; rw [← pb.basis.sum_repr x]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : pb.basis.repr x j = 0 := by
        by_contra hne; exact hS0 ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩⟩
      rw [hj, zero_smul]
    let m : Fin pb.dim := S.max' hS_ne
    have hm_ne : pb.basis.repr x m ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
    have hm_max : ∀ j : Fin pb.dim, m < j → pb.basis.repr x j = 0 := fun j hj ↦ by
      by_contra hne
      exact not_le_of_gt hj (S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩))
    have hm_lt : (m : ℕ) < Module.finrank K (∀ i, L i) := hdim ▸ m.isLt
    let y : ∀ i, L i := (pb.basis.repr x m)⁻¹ • Δ ^ (Module.finrank K (∀ i, L i) - 1 - (m : ℕ))
    have hxy1 : topPowerCoord hΔ hspan (x * y) = 1 := by
      conv_lhs => rw [← pb.basis.sum_repr x, Finset.sum_mul, map_sum]
      rw [Finset.sum_eq_single m]
      · rw [pb.basis_eq_pow, hgen]
        dsimp only [y]
        rw [smul_mul_smul_comm, ← pow_add,
          show (m : ℕ) + (Module.finrank K (∀ i, L i) - 1 - (m : ℕ)) =
            Module.finrank K (∀ i, L i) - 1 by omega,
          mul_inv_cancel₀ hm_ne, one_smul, topPowerCoord_pow_top]
      · intro j _ hjm
        rcases lt_trichotomy j m with hlt | rfl | hgt
        · have hjlt : (j : ℕ) < (m : ℕ) := hlt
          rw [pb.basis_eq_pow, hgen]
          dsimp only [y]
          rw [smul_mul_smul_comm, ← pow_add, map_smul, topPowerCoord_pow_lt hΔ hspan (by omega),
            smul_zero]
        · exact absurd rfl hjm
        · simp [hm_max j hgt]
      · exact fun h ↦ absurd (Finset.mem_univ m) h
    exact one_ne_zero (hxy1.symm.trans (hx y))
  exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ by simpa [mul_comm] using hy x⟩

/-- **Self-duality of a monogenic order.** Under `topPowerCoord`, $\mathcal{O}_K[\Delta]$ equals
its own dual $\mathcal{O}_K$-submodule. -/
theorem dualSubmodule_topPowerCoord_adjoin {Δ : ∀ i, L i} (hΔ : Δ ∈ prodIntegerOrder K L)
    (hspan : Submodule.span K (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)) : Set (∀ i, L i)) = ⊤) :
    (topPowerCoord hΔ hspan).mulBilinForm.dualSubmodule
        (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i))).toSubmodule =
      (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i))).toSubmodule := by
  set Λ := Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i))
  let pb := monogenicPowerBasisK hΔ hspan
  have hdim : pb.dim = Module.finrank K (∀ i, L i) := rfl
  have hgen : pb.gen = Δ := rfl
  have hN : 0 < Module.finrank K (∀ i, L i) := finrank_pi_pos K L
  have hmem_Λ_coord : ∀ z ∈ Λ, ∀ j : Fin pb.dim, pb.basis.repr z j ∈ (1 : Submodule 𝒪[K] K) := by
    intro z hz j
    rw [← Subalgebra.mem_toSubmodule, toSubmodule_adjoin_eq_span_pow hΔ, ← hdim,
      Submodule.mem_span_range_iff_exists_fun] at hz
    obtain ⟨c, rfl⟩ := hz
    have hsum : ∑ i : Fin pb.dim, c i • Δ ^ (i : ℕ) =
        ∑ i : Fin pb.dim, (algebraMap 𝒪[K] K (c i)) • pb.basis i :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [pb.basis_eq_pow, hgen, IsScalarTower.algebraMap_smul K (c i)]
    change pb.basis.repr (∑ i : Fin pb.dim, c i • Δ ^ (i : ℕ)) j ∈ (1 : Submodule 𝒪[K] K)
    rw [hsum, pb.basis.repr_sum_self]; exact Submodule.mem_one.mpr ⟨c j, rfl⟩
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx y hy ↦ hmem_Λ_coord (x * y) (Λ.mul_mem hx hy) _)
  have hcoord : ∀ k : ℕ, (hk : k < pb.dim) →
      pb.basis.repr x ⟨pb.dim - 1 - k, by omega⟩ ∈ (1 : Submodule 𝒪[K] K) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      set idx : Fin pb.dim := ⟨pb.dim - 1 - k, by omega⟩
      have hval_mem : topPowerCoord hΔ hspan (x * Δ ^ k) ∈ (1 : Submodule 𝒪[K] K) :=
        hx (Δ ^ k) (Subalgebra.pow_mem Λ (Algebra.self_mem_adjoin_singleton 𝒪[K] Δ) k)
      have hexpand : topPowerCoord hΔ hspan (x * Δ ^ k) = pb.basis.repr x idx +
          ∑ j ∈ Finset.univ.filter (fun j : Fin pb.dim ↦ idx < j),
            pb.basis.repr x j * topPowerCoord hΔ hspan (Δ ^ ((j : ℕ) + k)) := by
        conv_lhs => rw [← pb.basis.sum_repr x, Finset.sum_mul, map_sum,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
        have hmain : topPowerCoord hΔ hspan (pb.basis.repr x idx • pb.basis idx * Δ ^ k) =
            pb.basis.repr x idx := by
          rw [pb.basis_eq_pow, hgen, smul_mul_assoc, ← pow_add, map_smul, smul_eq_mul,
            show (idx : ℕ) + k = Module.finrank K (∀ i, L i) - 1 by dsimp [idx]; omega,
            topPowerCoord_pow_top, mul_one]
        rw [hmain]; congr 1
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase idx) (fun j ↦ idx < j)]
        have hlow : ∑ j ∈ (Finset.univ.erase idx).filter (fun j ↦ ¬ idx < j),
            topPowerCoord hΔ hspan (pb.basis.repr x j • pb.basis j * Δ ^ k) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hjlt : (j : ℕ) < (idx : ℕ) := lt_of_le_of_ne
              (not_lt.mp (Finset.mem_filter.mp hj).2)
              (Fin.val_ne_of_ne (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1)
            rw [pb.basis_eq_pow, hgen, smul_mul_assoc, ← pow_add, map_smul,
              topPowerCoord_pow_lt hΔ hspan (by dsimp [idx] at hjlt; omega), smul_zero]
        rw [hlow, add_zero, show (Finset.univ.erase idx).filter (fun j ↦ idx < j) =
          Finset.univ.filter (fun j : Fin pb.dim ↦ idx < j) by
            ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
              and_true]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne', h⟩⟩]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [pb.basis_eq_pow, hgen, smul_mul_assoc, ← pow_add, map_smul, smul_eq_mul]
      have htail : (∑ j ∈ Finset.univ.filter (fun j : Fin pb.dim ↦ idx < j),
          pb.basis.repr x j * topPowerCoord hΔ hspan (Δ ^ ((j : ℕ) + k))) ∈
            (1 : Submodule 𝒪[K] K) := Submodule.sum_mem _ fun j hj ↦ by
        have hjgt : (idx : ℕ) < (j : ℕ) := (Finset.mem_filter.mp hj).2
        have hj_lt : (j : ℕ) < pb.dim := j.isLt
        set k' := pb.dim - 1 - (j : ℕ)
        have hj_eq : j = ⟨pb.dim - 1 - k', by omega⟩ := Fin.ext (by dsimp [k']; omega)
        have hc_mem : pb.basis.repr x j ∈ (1 : Submodule 𝒪[K] K) :=
          hj_eq ▸ ih k' (by dsimp [k', idx] at hjgt ⊢; omega) (by omega)
        have htop_mem : topPowerCoord hΔ hspan (Δ ^ ((j : ℕ) + k)) ∈ (1 : Submodule 𝒪[K] K) := by
          rw [topPowerCoord_def, Module.Basis.coord_apply]
          exact hmem_Λ_coord _
            (Subalgebra.pow_mem Λ (Algebra.self_mem_adjoin_singleton 𝒪[K] Δ) _) _
        simpa using Submodule.mul_mem_mul hc_mem htop_mem
      rw [hexpand] at hval_mem
      simpa using Submodule.sub_mem _ hval_mem htail
  rw [toSubmodule_adjoin_eq_span_pow hΔ, ← hdim, Submodule.mem_span_range_iff_exists_fun]
  have hall : ∀ j : Fin pb.dim, ∃ r : 𝒪[K], algebraMap 𝒪[K] K r = pb.basis.repr x j := fun j ↦ by
    have hj_lt : (j : ℕ) < pb.dim := j.isLt
    set k := pb.dim - 1 - (j : ℕ)
    have hj_eq : j = ⟨pb.dim - 1 - k, by omega⟩ := Fin.ext (by dsimp [k]; omega)
    exact hj_eq ▸ Submodule.mem_one.mp (hcoord k (by omega))
  choose c hc using hall
  refine ⟨c, (pb.basis.sum_repr x).symm ▸ Finset.sum_congr rfl fun j _ ↦ ?_⟩
  rw [pb.basis_eq_pow, hgen, ← hc j, IsScalarTower.algebraMap_smul K (c j)]

/-- **Conductor duality.** Under `topPowerCoord`, the dual of $\mathcal{O}_L$ equals the ambient
conductor submodule $\mathfrak{f}(\mathcal{O}_K[\Delta], \mathcal{O}_L)$. -/
theorem dualSubmodule_topPowerCoord_prodIntegerOrder {Δ : ∀ i, L i}
    (hΔ : Δ ∈ prodIntegerOrder K L)
    (hspan : Submodule.span K (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)) : Set (∀ i, L i)) = ⊤) :
    (topPowerCoord hΔ hspan).mulBilinForm.dualSubmodule (prodIntegerOrder K L).toSubmodule =
      (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i))).conductorSubmodule (prodIntegerOrder K L) := by
  set Λ := Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i))
  have hΛ_le : Λ ≤ prodIntegerOrder K L := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hΔ)
  have hself := dualSubmodule_topPowerCoord_adjoin hΔ hspan
  refine le_antisymm (fun x hx y hy ↦ ?_) (fun x hx y hy ↦ ?_)
  · change x * y ∈ Λ.toSubmodule
    rw [← hself]
    exact fun z hz ↦ by simpa [mul_assoc] using hx (y * z) ((prodIntegerOrder K L).mul_mem hy
      (hΛ_le hz))
  · have hxy : x * y ∈ Λ.toSubmodule := hx y hy
    rw [← hself] at hxy; simpa using hxy 1 Λ.one_mem

private lemma isLattice_conductorSubmodule {Δ : ∀ i, L i} (hΔ : Δ ∈ prodIntegerOrder K L)
    (hspan : Submodule.span K (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)) : Set (∀ i, L i)) = ⊤) :
    ((Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i))).conductorSubmodule
      (prodIntegerOrder K L)).IsFullLattice K := by
  have hfin : Module.Finite 𝒪[K] (prodIntegerOrder K L).toSubmodule :=
    Module.Finite.iff_fg.mpr (Submodule.IsLattice.fg K _)
  have hfree : Module.Free 𝒪[K] (prodIntegerOrder K L).toSubmodule := inferInstance
  classical
  let b0 := Module.Free.chooseBasis 𝒪[K] (prodIntegerOrder K L).toSubmodule
  let b := b0.extendOfIsFullLattice K
  let _ : Fintype (Module.Free.ChooseBasisIndex 𝒪[K] (prodIntegerOrder K L).toSubmodule) :=
    Fintype.ofFinite _
  have hO_span : (prodIntegerOrder K L).toSubmodule = Submodule.span 𝒪[K] (Set.range b) :=
    b0.span_range_extendOfIsFullLattice.symm
  have hB := nondegenerate_mulBilinForm_topPowerCoord hΔ hspan
  have hdual_eq : ((Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i))).conductorSubmodule
      (prodIntegerOrder K L)) =
      Submodule.span 𝒪[K]
        (Set.range ((topPowerCoord hΔ hspan).mulBilinForm.dualBasis hB b)) := by
    rw [← dualSubmodule_topPowerCoord_prodIntegerOrder hΔ hspan]
    conv_lhs => rw [hO_span]
    exact (topPowerCoord hΔ hspan).mulBilinForm.dualSubmodule_span_of_basis hB b
  rw [hdual_eq]
  exact Submodule.isFullLattice_span (Set.finite_range _)
    ((topPowerCoord hΔ hspan).mulBilinForm.dualBasis hB b).span_eq

/-- Equal index $[\Lambda : \mathfrak{f}(\Lambda, \mathcal{O}_L)] = [\mathcal{O}_L : \Lambda]$ for a
monogenic order $\Lambda = \mathcal{O}_K[\Delta] \subseteq \mathcal{O}_L$. -/
theorem natCard_quotient_conductorSubmodule_eq_index {Δ : ∀ i, L i}
    (hΔ : Δ ∈ prodIntegerOrder K L)
    (hspan : Submodule.span K (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)) : Set (∀ i, L i)) = ⊤) :
    Nat.card (↥(Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i))).toSubmodule ⧸
        ((Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i))).conductorSubmodule
          (prodIntegerOrder K L)).submoduleOf
          (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i))).toSubmodule) =
      Nat.card (prodIntegerOrder K L ⧸
        (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i))).toSubmodule.submoduleOf
          (prodIntegerOrder K L).toSubmodule) := by
  set Λ := Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i))
  set B := (topPowerCoord hΔ hspan).mulBilinForm
  let _ : Λ.toSubmodule.IsFullLattice K := isLattice_adjoin hΔ hspan
  have hB : B.Nondegenerate := nondegenerate_mulBilinForm_topPowerCoord hΔ hspan
  have hcard := natCard_quotient_dualSubmodule_eq hB
    (M₁ := (prodIntegerOrder K L).toSubmodule) (M₂ := Λ.toSubmodule)
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hΔ))
  have hD₂ : B.dualSubmodule Λ.toSubmodule = Λ.toSubmodule :=
    dualSubmodule_topPowerCoord_adjoin hΔ hspan
  have hD₁ : B.dualSubmodule (prodIntegerOrder K L).toSubmodule =
      Λ.conductorSubmodule (prodIntegerOrder K L) :=
    dualSubmodule_topPowerCoord_prodIntegerOrder hΔ hspan
  set S₁ := (B.dualSubmodule (prodIntegerOrder K L).toSubmodule).submoduleOf
    (B.dualSubmodule Λ.toSubmodule)
  set S₂ := (Λ.conductorSubmodule (prodIntegerOrder K L)).submoduleOf Λ.toSubmodule
  let e := Submodule.Quotient.equiv S₁ S₂ (LinearEquiv.ofEq _ _ hD₂) <| Submodule.ext fun x ↦ by
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, S₁, S₂]
    refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ⟨⟨x.val, hD₂.symm ▸ x.property⟩, ?_, rfl⟩⟩
    · have hxy_val : y.val = x.val := congrArg Subtype.val hxy
      change x.val ∈ Λ.conductorSubmodule (prodIntegerOrder K L)
      rw [← hxy_val, ← hD₁]; exact hy
    · change x.val ∈ B.dualSubmodule (prodIntegerOrder K L).toSubmodule
      rw [hD₁]; exact hx
  exact (Nat.card_congr e.toEquiv).symm.trans hcard

/-- Conductor index formula $[\mathcal{O}_L : \mathfrak{f}(\Lambda, \mathcal{O}_L)] = q^{2 n}$ when
$[\mathcal{O}_L : \Lambda] = q^n$. -/
theorem natCard_prodIntegerOrder_quotient_conductorSubmodule {Δ : ∀ i, L i}
    (hΔ : Δ ∈ prodIntegerOrder K L)
    (hspan : Submodule.span K (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)) : Set (∀ i, L i)) = ⊤)
    {n : ℕ}
    (hn : Nat.card (prodIntegerOrder K L ⧸
        (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i))).toSubmodule.submoduleOf
          (prodIntegerOrder K L).toSubmodule) = (Nat.card 𝓀[K]) ^ n) :
    Nat.card (prodIntegerOrder K L ⧸
        ((Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i))).conductorSubmodule
          (prodIntegerOrder K L)).submoduleOf (prodIntegerOrder K L).toSubmodule) =
      (Nat.card 𝓀[K]) ^ (2 * n) := by
  set Λ := Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i))
  set 𝔣 := Λ.conductorSubmodule (prodIntegerOrder K L)
  have hΛ_le : Λ ≤ prodIntegerOrder K L := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hΔ)
  have h𝔣_le_Λ : 𝔣 ≤ Λ.toSubmodule := fun x hx ↦ by simpa using hx 1 (prodIntegerOrder K L).one_mem
  set N₁ := Λ.toSubmodule.submoduleOf (prodIntegerOrder K L).toSubmodule
  set N₂ := 𝔣.submoduleOf (prodIntegerOrder K L).toSubmodule
  have hmul := Submodule.card_quotient_mul_card_quotient N₁ N₂ (fun _ hx ↦ h𝔣_le_Λ hx)
  let inc : Λ.toSubmodule →ₗ[𝒪[K]] (prodIntegerOrder K L).toSubmodule :=
    { toFun := fun x ↦ ⟨x.val, hΛ_le x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let φ := N₂.mkQ.comp inc
  have hker : LinearMap.ker φ = 𝔣.submoduleOf Λ.toSubmodule := by
    ext x
    change N₂.mkQ (inc x) = 0 ↔ x.val ∈ 𝔣
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  have hran : LinearMap.range φ = Submodule.map N₂.mkQ N₁ := by
    ext y; simp only [φ, inc, LinearMap.mem_range, LinearMap.comp_apply, Submodule.mem_map]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨⟨x.val, hΛ_le x.property⟩, x.property, hx⟩,
      fun ⟨z, hz, hy⟩ ↦ ⟨⟨z.val, hz⟩, hy⟩⟩
  let eqv := (Submodule.Quotient.equiv (𝔣.submoduleOf Λ.toSubmodule) (LinearMap.ker φ)
      (LinearEquiv.refl _ _) (by ext z; simp [hker])).trans
    (φ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hran))
  have hcard_map : Nat.card ↥(Submodule.map N₂.mkQ N₁) =
      Nat.card (prodIntegerOrder K L ⧸ N₁) :=
    (Nat.card_congr eqv.toEquiv).symm.trans
      (natCard_quotient_conductorSubmodule_eq_index hΔ hspan)
  rw [hcard_map] at hmul
  change Nat.card (prodIntegerOrder K L ⧸ N₁) * Nat.card (prodIntegerOrder K L ⧸ N₁) =
    Nat.card (prodIntegerOrder K L ⧸ N₂) at hmul
  rw [hn, ← pow_add, ← two_mul] at hmul
  exact hmul.symm

/-- **Rescaled self-duality and coincidence of dual-submodule and order zeta functions.** For a
monogenic order $\Lambda = \mathcal{O}_K[\Delta] \subseteq \mathcal{O}_L$ of index
$[\mathcal{O}_L : \Lambda] = q^n$, $\mathfrak{f}(\Lambda, \mathcal{O}_L) = c \mathcal{O}_L$ for
some $c \in (\prod_i L_i)^\times \cap \mathcal{O}_L$; under $\tilde{\lambda}(x) = \lambda(c x)$,
$\mathcal{O}_L$ and each $\mathcal{O}_{L_i}$ are self-dual, $\check{\Lambda} = c^{-1} \Lambda$ has
$[\check{\Lambda} : \mathcal{O}_L] = q^n$ and $\check{\Lambda} \simeq_\Lambda \Lambda$, and
$\zeta_{\Lambda, \check{\Lambda}}(s) = \zeta_\Lambda(s)$. -/
theorem exists_unit_conductor_and_rescaled_self_dual [DecidableEq ι]
    (Λ : Subalgebra 𝒪[K] (∀ i, L i)) {Δ : ∀ i, L i}
    (hΔ : Δ ∈ prodIntegerOrder K L)
    (hΛ : Λ = Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)))
    (hspan : Submodule.span K (Λ : Set (∀ i, L i)) = ⊤) {n : ℕ}
    (hn : Nat.card (prodIntegerOrder K L ⧸
        Λ.toSubmodule.submoduleOf (prodIntegerOrder K L).toSubmodule) = (Nat.card 𝓀[K]) ^ n) :
    let ℓ₀ := topPowerCoord hΔ (hΛ ▸ hspan)
    ∃ c : (∀ i, L i)ˣ,
      (c : ∀ i, L i) ∈ prodIntegerOrder K L ∧
      Λ.conductorSubmodule (prodIntegerOrder K L) =
        (c : ∀ i, L i) • (prodIntegerOrder K L).toSubmodule ∧
      (LinearMap.rescaledLinearForm ℓ₀ (c : ∀ i, L i)).mulBilinForm.Nondegenerate ∧
      (LinearMap.rescaledLinearForm ℓ₀ (c : ∀ i, L i)).mulBilinForm.dualSubmodule
          (prodIntegerOrder K L).toSubmodule = (prodIntegerOrder K L).toSubmodule ∧
      (∀ i : ι,
        ((LinearMap.rescaledLinearForm ℓ₀ (c : ∀ j, L j)).comp
          (LinearMap.single K L i)).mulBilinForm.dualSubmodule (integerSubmodule K (L i)) =
          integerSubmodule K (L i)) ∧
      (Subalgebra.dualOrderSubmodule
          (LinearMap.rescaledLinearForm ℓ₀ (c : ∀ i, L i)) Λ).restrictScalars 𝒪[K] =
        (↑c⁻¹ : ∀ i, L i) • Λ.toSubmodule ∧
      (prodIntegerOrder K L).toSubmodule ≤
        (Subalgebra.dualOrderSubmodule
          (LinearMap.rescaledLinearForm ℓ₀ (c : ∀ i, L i)) Λ).restrictScalars 𝒪[K] ∧
      Nat.card (Subalgebra.dualOrderSubmodule
            (LinearMap.rescaledLinearForm ℓ₀ (c : ∀ i, L i)) Λ ⧸
          (prodIntegerOrder K L).toSubmodule.submoduleOf
            ((Subalgebra.dualOrderSubmodule
              (LinearMap.rescaledLinearForm ℓ₀ (c : ∀ i, L i)) Λ).restrictScalars
              𝒪[K])) = (Nat.card 𝓀[K]) ^ n ∧
      Nonempty (Subalgebra.dualOrderSubmodule
          (LinearMap.rescaledLinearForm ℓ₀ (c : ∀ i, L i)) Λ ≃ₗ[Λ] Λ) ∧
      ∀ s : ℂ,
        (Summable (fun J : Submodule.finiteIndexSubmodules Λ
              (Subalgebra.dualOrderSubmodule
                (LinearMap.rescaledLinearForm ℓ₀ (c : ∀ i, L i)) Λ) ↦
            ((Nat.card (Subalgebra.dualOrderSubmodule
                (LinearMap.rescaledLinearForm ℓ₀ (c : ∀ i, L i)) Λ ⧸ J.val) : ℂ) ^ s)⁻¹) ↔
          Summable (fun I : Ideal.finiteIndexIdeals Λ ↦
            ((Nat.card (Λ ⧸ I.val) : ℂ) ^ s)⁻¹)) ∧
        Submodule.submoduleZeta Λ
            (Subalgebra.dualOrderSubmodule
              (LinearMap.rescaledLinearForm ℓ₀ (c : ∀ i, L i)) Λ) s =
          Ideal.idealZeta Λ s := by
  classical
  have hspan' : Submodule.span K
      (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i)) : Set (∀ i, L i)) = ⊤ := hΛ ▸ hspan
  set ℓ₀ := topPowerCoord hΔ hspan'
  set 𝔣 := Λ.conductorSubmodule (prodIntegerOrder K L)
  have h𝔣_eq : 𝔣 =
      (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i))).conductorSubmodule (prodIntegerOrder K L) := by
    rw [← hΛ]
  have hΛ_sub : Λ.toSubmodule = (Algebra.adjoin 𝒪[K] ({Δ} : Set (∀ i, L i))).toSubmodule :=
    congrArg Subalgebra.toSubmodule hΛ
  have hΛ_le : Λ ≤ prodIntegerOrder K L :=
    hΛ.symm ▸ Algebra.adjoin_le (Set.singleton_subset_iff.mpr hΔ)
  let _ : 𝔣.IsFullLattice K := h𝔣_eq.symm ▸ isLattice_conductorSubmodule hΔ hspan'
  obtain ⟨c, hc_eq⟩ := exists_unit_smul_prodIntegerOrder_of_isLattice 𝔣 <|
    Submodule.mul_le.mpr fun a ha x hx y hy ↦ by
      rw [mul_assoc, mul_left_comm a x y]; exact hx (a * y) ((prodIntegerOrder K L).mul_mem ha hy)
  have hc_in_𝔣 : (c : ∀ i, L i) ∈ 𝔣 := hc_eq ▸ ⟨1, (prodIntegerOrder K L).one_mem, mul_one _⟩
  have hc_mem : (c : ∀ i, L i) ∈ prodIntegerOrder K L :=
    hΛ_le (by simpa using hc_in_𝔣 1 (prodIntegerOrder K L).one_mem)
  set ℓ₁ := LinearMap.rescaledLinearForm ℓ₀ (c : ∀ i, L i)
  have hB' : ℓ₁.mulBilinForm.Nondegenerate :=
    LinearMap.nondegenerate_mulBilinForm_rescaledLinearForm
      (nondegenerate_mulBilinForm_topPowerCoord hΔ hspan') c
  have hOL_dual : ℓ₁.mulBilinForm.dualSubmodule (prodIntegerOrder K L).toSubmodule =
      (prodIntegerOrder K L).toSubmodule := by
    rw [LinearMap.dualSubmodule_mulBilinForm_rescaledLinearForm,
      dualSubmodule_topPowerCoord_prodIntegerOrder, ← h𝔣_eq, hc_eq, ← mul_smul]
    change (c⁻¹ * c : (∀ i, L i)ˣ) • (prodIntegerOrder K L).toSubmodule = _
    rw [inv_mul_cancel, one_smul]
  have hcoord_dual : ∀ i : ι,
      (ℓ₁.comp (LinearMap.single K L i)).mulBilinForm.dualSubmodule (integerSubmodule K (L i)) =
        integerSubmodule K (L i) := by
    intro i; ext xi; constructor
    · intro hxi
      have hsd : Pi.single i xi ∈
          ℓ₁.mulBilinForm.dualSubmodule (prodIntegerOrder K L).toSubmodule := fun y hy ↦ by
        have hmul : Pi.single i xi * y = LinearMap.single K L i (xi * y i) := by
          ext j; by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]
        rw [LinearMap.mulBilinForm_apply, hmul]; exact hxi (y i) (hy i)
      rw [hOL_dual] at hsd; simpa using hsd i
    · intro hxi yi hyi
      have hsx : Pi.single i xi ∈ (prodIntegerOrder K L).toSubmodule := fun j ↦ by
        by_cases hji : j = i; · subst hji; rw [Pi.single_eq_same]; exact hxi
        · simp [hji]
      have hsy : Pi.single i yi ∈ (prodIntegerOrder K L).toSubmodule := fun j ↦ by
        by_cases hji : j = i; · subst hji; rw [Pi.single_eq_same]; exact hyi
        · simp [hji]
      rw [← hOL_dual] at hsx
      have hmul : Pi.single i xi * Pi.single i yi = LinearMap.single K L i (xi * yi) := by
        ext j; by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]
      simpa [LinearMap.mulBilinForm_apply, hmul] using hsx (Pi.single i yi) hsy
  set Λ_dual := Subalgebra.dualOrderSubmodule ℓ₁ Λ
  have hΛ_dual_eq : Λ_dual.restrictScalars 𝒪[K] = (↑c⁻¹ : ∀ i, L i) • Λ.toSubmodule := by
    rw [Subalgebra.restrictScalars_dualOrderSubmodule,
      LinearMap.dualSubmodule_mulBilinForm_rescaledLinearForm,
      hΛ_sub, dualSubmodule_topPowerCoord_adjoin]
  have hOL_le_dual : (prodIntegerOrder K L).toSubmodule ≤ Λ_dual.restrictScalars 𝒪[K] := by
    rw [← hOL_dual, Subalgebra.restrictScalars_dualOrderSubmodule]
    exact ℓ₁.mulBilinForm.dualSubmodule_anti hΛ_le
  let e_scale : Λ_dual.restrictScalars 𝒪[K] ≃ₗ[𝒪[K]] Λ.toSubmodule :=
    { toFun := fun x ↦ ⟨(c : ∀ i, L i) * x.val, by
        have hx : x.val ∈ (↑c⁻¹ : ∀ i, L i) • Λ.toSubmodule := hΛ_dual_eq ▸ x.property
        obtain ⟨z, hz, hzx⟩ := hx; simpa [← hzx, smul_eq_mul, ← mul_assoc] using hz⟩
      invFun := fun z ↦ ⟨(↑c⁻¹ : ∀ i, L i) * z.val, by
        have hmem : (↑c⁻¹ : ∀ i, L i) * z.val ∈ (↑c⁻¹ : ∀ i, L i) • Λ.toSubmodule :=
          ⟨z.val, z.property, rfl⟩
        exact hΛ_dual_eq.symm ▸ hmem⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add _ x.val y.val)
      map_smul' := fun r x ↦ Subtype.ext (mul_smul_comm r (c : ∀ i, L i) x.val)
      left_inv := fun x ↦ Subtype.ext <| by simp [← mul_assoc]
      right_inv := fun z ↦ Subtype.ext <| by simp [← mul_assoc] }
  have hmap_OL : Submodule.map e_scale.toLinearMap
      ((prodIntegerOrder K L).toSubmodule.submoduleOf (Λ_dual.restrictScalars 𝒪[K])) =
      𝔣.submoduleOf Λ.toSubmodule := Submodule.ext fun z ↦
    ⟨fun ⟨x, hxOL, hxz⟩ ↦ by
       subst hxz; change (c : ∀ i, L i) * x.val ∈ 𝔣; rw [hc_eq]; exact ⟨x.val, hxOL, rfl⟩,
     fun hz ↦ by
       obtain ⟨y, hyOL, hyz⟩ := hc_eq ▸ hz
       exact ⟨⟨y, hOL_le_dual hyOL⟩, hyOL, Subtype.ext hyz⟩⟩
  have hcard_cond : Nat.card (↥Λ.toSubmodule ⧸ 𝔣.submoduleOf Λ.toSubmodule) =
      (Nat.card 𝓀[K]) ^ n := by
    cases hΛ
    exact (natCard_quotient_conductorSubmodule_eq_index hΔ hspan').trans hn
  have hcard_dual : Nat.card (Λ_dual ⧸
      (prodIntegerOrder K L).toSubmodule.submoduleOf (Λ_dual.restrictScalars 𝒪[K])) =
      (Nat.card 𝓀[K]) ^ n :=
    (Nat.card_congr (Submodule.Quotient.equiv _ _ e_scale hmap_OL).toEquiv).trans hcard_cond
  let e_Λ : Λ_dual ≃ₗ[Λ] Λ :=
    { toFun := fun x ↦ e_scale x
      invFun := fun z ↦ e_scale.symm z
      map_add' := e_scale.map_add'
      map_smul' := fun a x ↦ Subtype.ext <| by
        change (c : ∀ i, L i) * (a.val * x.val) = a.val * ((c : ∀ i, L i) * x.val); ring
      left_inv := e_scale.left_inv
      right_inv := e_scale.right_inv }
  refine ⟨c, hc_mem, hc_eq, hB', hOL_dual, hcoord_dual, hΛ_dual_eq, hOL_le_dual, hcard_dual,
    ⟨e_Λ⟩, fun s ↦ ⟨?_, ?_⟩⟩
  · exact (Submodule.summable_submoduleZeta_congr e_Λ s).trans
      (Submodule.summable_submoduleZeta_self_iff Λ s)
  · exact (Submodule.submoduleZeta_congr e_Λ s).trans
      (Submodule.submoduleZeta_self_eq_idealZeta Λ s)

end MonogenicSelfDuality

local instance instFactPrimeThreeMD : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Concrete triadic benchmark: the monogenic order $\mathbb{Z}_3[0] \subseteq \mathbb{Q}_3$ has
quotient cardinality $1 = 3^0$ inside $\mathcal{O}_{\mathbb{Q}_3}$. -/
theorem natCard_quotient_adjoin_zero_padic_three :
    Nat.card (prodIntegerOrder ℚ_[3] (fun _ : Fin 1 ↦ ℚ_[3]) ⧸
        Submodule.submoduleOf
          (Algebra.adjoin 𝒪[ℚ_[3]] ({(0 : Fin 1 → ℚ_[3])} : Set (Fin 1 → ℚ_[3]))).toSubmodule
          (prodIntegerOrder ℚ_[3] (fun _ : Fin 1 ↦ ℚ_[3])).toSubmodule) = 1 := by
  have htop : Submodule.submoduleOf
      (Algebra.adjoin 𝒪[ℚ_[3]] ({(0 : Fin 1 → ℚ_[3])} : Set (Fin 1 → ℚ_[3]))).toSubmodule
      (prodIntegerOrder ℚ_[3] (fun _ : Fin 1 ↦ ℚ_[3])).toSubmodule = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ by
      have hx0 : x.val = algebraMap 𝒪[ℚ_[3]] (Fin 1 → ℚ_[3]) ⟨x.val 0, x.property 0⟩ := by
        ext i; fin_cases i; rfl
      change x.val ∈ Algebra.adjoin 𝒪[ℚ_[3]] ({(0 : Fin 1 → ℚ_[3])} : Set (Fin 1 → ℚ_[3]))
      rw [hx0]
      exact Subalgebra.algebraMap_mem _ _
  rw [htop]
  exact Nat.card_unique

end EtaleOrder
