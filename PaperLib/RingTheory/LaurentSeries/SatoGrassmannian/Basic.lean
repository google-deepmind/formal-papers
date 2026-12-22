module

public import TauCeti.RingTheory.LaurentSeries.Lattice

/-!
# Commensurable Subspaces, Tate Lattices, and the Algebraic Sato Grassmannian

Over a field $K$, the shifted valuation lattices $U_a = X^a K\llbracket X \rrbracket$ ($a \in
\mathbb{Z}$) form a decreasing chain of open bounded $K$-subspaces of $K((X))$ with
finite-dimensional quotients $U_a / U_b \simeq_K K^{b - a}$ ($a \le b$). This module establishes
the core definitions, topological characterizations, and Chasles cocycle law for the algebraic
Sato Grassmannian $\mathrm{Gr}(K)$:

1. **Commensurable subspaces and relative virtual dimension**: `IsCommensurable`, equivalence
   relation laws (`isCommensurable_refl`, `IsCommensurable.symm`, `IsCommensurable.trans`,
   `equivalence_isCommensurable`), `relDim`, and the Chasles cocycle law
   `IsCommensurable.relDim_add_relDim`.
2. **Tate lattices, `SatoGrassmannian`, and `mayaSet`**: `IsSatoSubspace`, bundled
   `SatoGrassmannian K` with `SetLike`, `ofLattice`, `basePoint`, `Inhabited`, `Nontrivial`,
   virtual dimension `SatoGrassmannian.index`, and the order-profile Maya set `mayaSet`.
3. **Open-commensurable characterizations and cocycle laws**:
   `isOpen_submodule_iff_exists_lattice_le`,
   `isSatoSubspace_iff_exists_lattice_le_and_finiteDimensional`,
   `isSatoSubspace_iff_exists_lattice_le_and_isCommensurable`,
   `isSatoSubspace_iff_isOpen_and_isCommensurable`, mutual commensurability on `SatoGrassmannian K`,
   `SatoGrassmannian.relDim_cocycle`, and `SatoGrassmannian.relDim_eq_index_sub_index`.

## Main declarations

- `LaurentSeries.IsCommensurable`, `LaurentSeries.equivalence_isCommensurable`,
  `LaurentSeries.relDim`, `LaurentSeries.IsCommensurable.relDim_add_relDim`
- `LaurentSeries.IsSatoSubspace`, `LaurentSeries.SatoGrassmannian`,
  `LaurentSeries.SatoGrassmannian.ofLattice`, `LaurentSeries.SatoGrassmannian.basePoint`,
  `LaurentSeries.SatoGrassmannian.index`, `LaurentSeries.mayaSet`
- `LaurentSeries.isOpen_submodule_iff_exists_lattice_le`,
  `LaurentSeries.isSatoSubspace_iff_exists_lattice_le_and_finiteDimensional`,
  `LaurentSeries.isSatoSubspace_iff_exists_lattice_le_and_isCommensurable`,
  `LaurentSeries.isSatoSubspace_iff_isOpen_and_isCommensurable`,
  `LaurentSeries.SatoGrassmannian.isCommensurable`,
  `LaurentSeries.SatoGrassmannian.relDim_cocycle`,
  `LaurentSeries.SatoGrassmannian.relDim_eq_index_sub_index`

## References

* Alexander Alexandrov, *On W-operators and superintegrability for dessins d'enfant*,
  arXiv:2212.10952 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open HahnSeries
open scoped LaurentSeries PowerSeries

namespace LaurentSeries

section PrivateHelpers

variable {K : Type*} [Field K]

private noncomputable def quotComapInfLeftEquiv (W₁ W₂ : Submodule K K⸨X⸩) :
    (W₁ ⧸ (W₁ ⊓ W₂).comap W₁.subtype) ≃ₗ[K] (W₁ ⧸ W₂.comap W₁.subtype) :=
  Submodule.quotEquivOfEq _ _ (by ext x; simp)

private noncomputable def quotComapInfRightEquiv (W₁ W₂ : Submodule K K⸨X⸩) :
    (W₂ ⧸ (W₁ ⊓ W₂).comap W₂.subtype) ≃ₗ[K] (W₂ ⧸ W₁.comap W₂.subtype) :=
  Submodule.quotEquivOfEq _ _ (by ext x; simp)

private lemma subsingleton_quotient_comap_of_le {W₁ W₂ : Submodule K K⸨X⸩} (h : W₁ ≤ W₂) :
    Subsingleton (W₁ ⧸ W₂.comap W₁.subtype) :=
  Submodule.Quotient.subsingleton_iff.mpr (Submodule.comap_subtype_eq_top.mpr h)

private lemma quotient_comap_inclusion_injective {W₁ W₂ N : Submodule K K⸨X⸩} (hW : W₁ ≤ W₂) :
    Function.Injective
      (Submodule.mapQ (N.comap W₁.subtype) (N.comap W₂.subtype) (Submodule.inclusion hW)
        fun _ hx ↦ hx) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  change (Submodule.Quotient.mk ⟨x.val, hW x.property⟩ : W₂ ⧸ N.comap W₂.subtype) = 0 at hq
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hq
  exact (Submodule.Quotient.mk_eq_zero _).mpr hq

private lemma ker_factor_comap_eq_range_mapQ {W M N : Submodule K K⸨X⸩}
    (hNM : N ≤ M) (hMW : M ≤ W) :
    LinearMap.ker (Submodule.factor (Submodule.comap_mono (f := W.subtype) hNM)) =
      LinearMap.range
        (Submodule.mapQ (N.comap M.subtype) (N.comap W.subtype) (Submodule.inclusion hMW)
          fun _ hx ↦ hx) := by
  ext q; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  change (Submodule.Quotient.mk x : W ⧸ M.comap W.subtype) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  refine ⟨fun hx ↦ ⟨Submodule.Quotient.mk ⟨x.val, hx⟩, rfl⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  change (Submodule.Quotient.mk ⟨y.val, hMW y.property⟩ : W ⧸ N.comap W.subtype) =
      Submodule.Quotient.mk x at hz
  rw [Submodule.Quotient.eq, Submodule.mem_comap] at hz
  have hsub : y.val - x.val ∈ M := hNM hz
  change x.val ∈ M
  rw [show x.val = y.val - (y.val - x.val) from (sub_sub_cancel y.val x.val).symm]
  exact M.sub_mem y.property hsub

private lemma finrank_quotient_comap_add {W M N : Submodule K K⸨X⸩}
    (hNM : N ≤ M) (hMW : M ≤ W) (hfin : FiniteDimensional K (W ⧸ N.comap W.subtype)) :
    FiniteDimensional K (W ⧸ M.comap W.subtype) ∧
      FiniteDimensional K (M ⧸ N.comap M.subtype) ∧
      Module.finrank K (W ⧸ N.comap W.subtype) =
        Module.finrank K (W ⧸ M.comap W.subtype) +
          Module.finrank K (M ⧸ N.comap M.subtype) := by
  let f := Submodule.mapQ (N.comap M.subtype) (N.comap W.subtype) (Submodule.inclusion hMW)
    fun _ hx ↦ hx
  let g := Submodule.factor (Submodule.comap_mono (f := W.subtype) hNM)
  have hf_inj : Function.Injective f := quotient_comap_inclusion_injective hMW
  have hg_surj : Function.Surjective g := Submodule.factor_surjective (Submodule.comap_mono hNM)
  refine ⟨FiniteDimensional.of_surjective g hg_surj, FiniteDimensional.of_injective f hf_inj, ?_⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.range_eq_top.mpr hg_surj, finrank_top, ker_factor_comap_eq_range_mapQ hNM hMW,
    LinearMap.finrank_range_of_inj hf_inj] at hrn
  exact hrn.symm

private lemma finiteDimensional_quotient_comap_of_nested {W M N : Submodule K K⸨X⸩}
    (hNM : N ≤ M) (hMW : M ≤ W)
    (hWM : FiniteDimensional K (W ⧸ M.comap W.subtype))
    (hMN : FiniteDimensional K (M ⧸ N.comap M.subtype)) :
    FiniteDimensional K (W ⧸ N.comap W.subtype) := by
  let f := Submodule.mapQ (N.comap M.subtype) (N.comap W.subtype) (Submodule.inclusion hMW)
    fun _ hx ↦ hx
  let g := Submodule.factor (Submodule.comap_mono (f := W.subtype) hNM)
  have hker_fin : FiniteDimensional K ↥(LinearMap.ker g) := by
    rw [ker_factor_comap_eq_range_mapQ hNM hMW]
    exact LinearMap.finiteDimensional_range f
  have htop_map_fg : ((⊤ : Submodule K (W ⧸ N.comap W.subtype)).map g).FG :=
    (Module.finite_def.mp hWM).of_le le_top
  have hinf_fg : (⊤ ⊓ LinearMap.ker g).FG := by
    rw [top_inf_eq]; exact Module.Finite.iff_fg.mp hker_fin
  exact Module.finite_def.mpr (Submodule.fg_of_fg_map_of_fg_inf_ker g htop_map_fg hinf_fg)

private lemma finiteDimensional_quotient_comap_mono_left {W₁ W₂ N : Submodule K K⸨X⸩}
    (hW : W₁ ≤ W₂) (hfin : FiniteDimensional K (W₂ ⧸ N.comap W₂.subtype)) :
    FiniteDimensional K (W₁ ⧸ N.comap W₁.subtype) :=
  FiniteDimensional.of_injective _ (quotient_comap_inclusion_injective hW)

private lemma finiteDimensional_quotient_comap_anti_right {W N₁ N₂ : Submodule K K⸨X⸩}
    (hN : N₁ ≤ N₂) (hfin : FiniteDimensional K (W ⧸ N₁.comap W.subtype)) :
    FiniteDimensional K (W ⧸ N₂.comap W.subtype) :=
  FiniteDimensional.of_surjective (Submodule.factor (Submodule.comap_mono hN))
    (Submodule.factor_surjective (Submodule.comap_mono hN))

end PrivateHelpers

section Commensurable

variable {K : Type*} [Field K]
/-- Two $K$-subspaces $W_1, W_2 \subseteq K((X))$ are commensurable if both relative quotients
$W_1 / (W_1 \cap W_2)$ and $W_2 / (W_1 \cap W_2)$ are finite-dimensional over $K$. -/
def IsCommensurable (W₁ W₂ : Submodule K K⸨X⸩) : Prop :=
  FiniteDimensional K (W₁ ⧸ (W₁ ⊓ W₂).comap W₁.subtype) ∧
    FiniteDimensional K (W₂ ⧸ (W₁ ⊓ W₂).comap W₂.subtype)

/-- Logical equivalence characterizing `IsCommensurable W₁ W₂`. -/
@[simp, grind =] theorem isCommensurable_iff {W₁ W₂ : Submodule K K⸨X⸩} :
    IsCommensurable W₁ W₂ ↔
      FiniteDimensional K (W₁ ⧸ (W₁ ⊓ W₂).comap W₁.subtype) ∧
        FiniteDimensional K (W₂ ⧸ (W₁ ⊓ W₂).comap W₂.subtype) := Iff.rfl

/-- Every $K$-subspace of $K((X))$ is commensurable with itself. -/
theorem isCommensurable_refl (W : Submodule K K⸨X⸩) : IsCommensurable W W := by
  have hsub : Subsingleton (W ⧸ (W ⊓ W).comap W.subtype) :=
    subsingleton_quotient_comap_of_le (le_inf le_rfl le_rfl)
  exact ⟨inferInstance, inferInstance⟩

/-- Commensurability of $K$-subspaces of $K((X))$ is symmetric. -/
theorem IsCommensurable.symm {W₁ W₂ : Submodule K K⸨X⸩} (h : IsCommensurable W₁ W₂) :
    IsCommensurable W₂ W₁ := by
  have h₁ := h.1; have h₂ := h.2
  exact ⟨LinearEquiv.finiteDimensional (Submodule.quotEquivOfEq _ _ (by rw [inf_comm])),
    LinearEquiv.finiteDimensional (Submodule.quotEquivOfEq _ _ (by rw [inf_comm]))⟩

/-- Symmetric equivalence for `IsCommensurable`. -/
theorem isCommensurable_comm {W₁ W₂ : Submodule K K⸨X⸩} :
    IsCommensurable W₁ W₂ ↔ IsCommensurable W₂ W₁ :=
  ⟨IsCommensurable.symm, IsCommensurable.symm⟩

private lemma IsCommensurable.finiteDimensional_left {W₁ W₂ : Submodule K K⸨X⸩}
    (h : IsCommensurable W₁ W₂) : FiniteDimensional K (W₁ ⧸ W₂.comap W₁.subtype) := by
  have h₁ := h.1; exact LinearEquiv.finiteDimensional (quotComapInfLeftEquiv W₁ W₂)

private lemma finiteDimensional_quotient_triple_inf {W₁ W₂ W₃ : Submodule K K⸨X⸩}
    (h₁₂ : FiniteDimensional K (W₁ ⧸ (W₁ ⊓ W₂).comap W₁.subtype))
    (h₂₃ : FiniteDimensional K (W₂ ⧸ W₃.comap W₂.subtype)) :
    FiniteDimensional K (W₁ ⧸ (W₁ ⊓ W₂ ⊓ W₃).comap W₁.subtype) := by
  have hmid : FiniteDimensional K (↥(W₁ ⊓ W₂) ⧸ W₃.comap (W₁ ⊓ W₂).subtype) :=
    finiteDimensional_quotient_comap_mono_left inf_le_right h₂₃
  have e : (↥(W₁ ⊓ W₂) ⧸ W₃.comap (W₁ ⊓ W₂).subtype) ≃ₗ[K]
      (↥(W₁ ⊓ W₂) ⧸ (W₁ ⊓ W₂ ⊓ W₃).comap (W₁ ⊓ W₂).subtype) :=
    Submodule.quotEquivOfEq _ _ (by ext x; simp)
  exact finiteDimensional_quotient_comap_of_nested inf_le_left inf_le_left h₁₂
    (LinearEquiv.finiteDimensional e)

/-- Commensurability of $K$-subspaces of $K((X))$ is transitive. -/
theorem IsCommensurable.trans {W₁ W₂ W₃ : Submodule K K⸨X⸩}
    (h₁₂ : IsCommensurable W₁ W₂) (h₂₃ : IsCommensurable W₂ W₃) :
    IsCommensurable W₁ W₃ := by
  have h₁ : FiniteDimensional K (W₁ ⧸ W₃.comap W₁.subtype) :=
    finiteDimensional_quotient_comap_anti_right inf_le_right
      (finiteDimensional_quotient_triple_inf h₁₂.1 h₂₃.finiteDimensional_left)
  have h₃ : FiniteDimensional K (W₃ ⧸ W₁.comap W₃.subtype) :=
    finiteDimensional_quotient_comap_anti_right inf_le_right
      (finiteDimensional_quotient_triple_inf h₂₃.symm.1 h₁₂.symm.finiteDimensional_left)
  exact ⟨LinearEquiv.finiteDimensional (quotComapInfLeftEquiv W₁ W₃).symm,
    LinearEquiv.finiteDimensional (quotComapInfRightEquiv W₁ W₃).symm⟩

/-- `IsCommensurable` is an equivalence relation on $K$-subspaces of $K((X))$. -/
theorem equivalence_isCommensurable : Equivalence (IsCommensurable (K := K)) :=
  ⟨isCommensurable_refl, IsCommensurable.symm, IsCommensurable.trans⟩

/-- Difference of quotient `finrank`s
$\dim_K(W_1 / (W_1 \cap W_2)) - \dim_K(W_2 / (W_1 \cap W_2)) \in \mathbb{Z}$ for arbitrary
$K$-subspaces $W_1, W_2 \subseteq K((X))$, realizing their relative virtual dimension
$\dim_{\mathrm{rel}}(W_1, W_2)$ whenever `IsCommensurable W₁ W₂` holds. -/
noncomputable def relDim (W₁ W₂ : Submodule K K⸨X⸩) : ℤ :=
  (Module.finrank K (W₁ ⧸ (W₁ ⊓ W₂).comap W₁.subtype) : ℤ) -
    (Module.finrank K (W₂ ⧸ (W₁ ⊓ W₂).comap W₂.subtype) : ℤ)

/-- Explicit unfolding of `relDim` as the difference of quotient `finrank`s. -/
lemma relDim_def (W₁ W₂ : Submodule K K⸨X⸩) :
    relDim W₁ W₂ =
      (Module.finrank K (W₁ ⧸ (W₁ ⊓ W₂).comap W₁.subtype) : ℤ) -
        (Module.finrank K (W₂ ⧸ (W₁ ⊓ W₂).comap W₂.subtype) : ℤ) := rfl

private lemma relDim_eq_sub_of_le {W₁ W₂ N : Submodule K K⸨X⸩}
    (hN₁ : N ≤ W₁) (hN₂ : N ≤ W₂)
    (hfin₁ : FiniteDimensional K (W₁ ⧸ N.comap W₁.subtype))
    (hfin₂ : FiniteDimensional K (W₂ ⧸ N.comap W₂.subtype)) :
    IsCommensurable W₁ W₂ ∧
      relDim W₁ W₂ =
        (Module.finrank K (W₁ ⧸ N.comap W₁.subtype) : ℤ) -
          (Module.finrank K (W₂ ⧸ N.comap W₂.subtype) : ℤ) := by
  have h1 := finrank_quotient_comap_add (le_inf hN₁ hN₂) (inf_le_left : W₁ ⊓ W₂ ≤ W₁) hfin₁
  have h2 := finrank_quotient_comap_add (le_inf hN₁ hN₂) (inf_le_right : W₁ ⊓ W₂ ≤ W₂) hfin₂
  refine ⟨⟨h1.1, h2.1⟩, ?_⟩
  rw [relDim_def, h1.2.2, h2.2.2]; omega

/-- **Chasles cocycle law** for mutually commensurable $K$-subspaces of $K((X))$:
$\dim_{\mathrm{rel}}(W_1, W_2) + \dim_{\mathrm{rel}}(W_2, W_3) = \dim_{\mathrm{rel}}(W_1, W_3)$. -/
theorem IsCommensurable.relDim_add_relDim {W₁ W₂ W₃ : Submodule K K⸨X⸩}
    (h₁₂ : IsCommensurable W₁ W₂) (h₂₃ : IsCommensurable W₂ W₃) :
    relDim W₁ W₂ + relDim W₂ W₃ = relDim W₁ W₃ := by
  let N := W₁ ⊓ W₂ ⊓ W₃
  have hN₁ : N ≤ W₁ := le_trans inf_le_left inf_le_left
  have hN₂ : N ≤ W₂ := le_trans inf_le_left inf_le_right
  have hN₃ : N ≤ W₃ := inf_le_right
  have hfin₁ : FiniteDimensional K (W₁ ⧸ N.comap W₁.subtype) :=
    finiteDimensional_quotient_triple_inf h₁₂.1 h₂₃.finiteDimensional_left
  have hfin₂ : FiniteDimensional K (W₂ ⧸ N.comap W₂.subtype) := by
    have h := finiteDimensional_quotient_triple_inf h₁₂.symm.1
      (h₁₂.trans h₂₃).finiteDimensional_left
    exact LinearEquiv.finiteDimensional
      (Submodule.quotEquivOfEq _ _ (show (W₂ ⊓ W₁ ⊓ W₃).comap W₂.subtype = N.comap W₂.subtype by
        rw [show W₂ ⊓ W₁ ⊓ W₃ = N by rw [inf_comm W₂ W₁]]))
  have hfin₃ : FiniteDimensional K (W₃ ⧸ N.comap W₃.subtype) := by
    have h := finiteDimensional_quotient_triple_inf h₂₃.symm.1 h₁₂.symm.finiteDimensional_left
    have heq : W₃ ⊓ W₂ ⊓ W₁ = N := by
      rw [inf_comm W₃ W₂, inf_assoc, inf_comm _ W₁, ← inf_assoc, inf_comm W₂ W₁]
    exact LinearEquiv.finiteDimensional
      (Submodule.quotEquivOfEq _ _ (show (W₃ ⊓ W₂ ⊓ W₁).comap W₃.subtype = N.comap W₃.subtype by
        rw [heq]))
  rw [(relDim_eq_sub_of_le hN₁ hN₂ hfin₁ hfin₂).2,
    (relDim_eq_sub_of_le hN₂ hN₃ hfin₂ hfin₃).2,
    (relDim_eq_sub_of_le hN₁ hN₃ hfin₁ hfin₃).2]
  ring

end Commensurable

section Definitions

variable {K : Type*} [Field K]
/-- A $K$-subspace $W \subseteq K((X))$ is a Sato subspace (or Tate lattice) if there exist
integers $a \le b$ such that $U_b \subseteq W \subseteq U_a$. -/
def IsSatoSubspace (W : Submodule K K⸨X⸩) : Prop :=
  ∃ a b : ℤ, a ≤ b ∧
    TauCeti.LaurentSeries.lattice K K b ≤ W ∧ W ≤ TauCeti.LaurentSeries.lattice K K a

/-- Logical equivalence characterizing `IsSatoSubspace W` via $U_b \subseteq W \subseteq U_a$. -/
@[simp, grind =] theorem isSatoSubspace_iff {W : Submodule K K⸨X⸩} :
    IsSatoSubspace W ↔
      ∃ a b : ℤ, a ≤ b ∧
        TauCeti.LaurentSeries.lattice K K b ≤ W ∧ W ≤ TauCeti.LaurentSeries.lattice K K a :=
  Iff.rfl

/-- Every shifted valuation lattice $U_a = X^a K\llbracket X \rrbracket$ is a Sato subspace. -/
theorem isSatoSubspace_lattice (a : ℤ) :
    IsSatoSubspace (TauCeti.LaurentSeries.lattice K K a) :=
  ⟨a, a, le_rfl, le_rfl, le_rfl⟩

variable (K) in
/-- The algebraic Sato Grassmannian $\mathrm{Gr}(K)$ of Sato subspaces (Tate lattices) inside
$K((X))$. -/
@[ext] structure SatoGrassmannian where
  /-- The underlying $K$-linear subspace of $K((X))$. -/
  toSubmodule : Submodule K K⸨X⸩
  /-- Proof that `toSubmodule` is sandwiched between two shifted valuation lattices. -/
  isSatoSubspace : IsSatoSubspace toSubmodule

namespace SatoGrassmannian

/-- Set-like membership of formal Laurent series in a point of `SatoGrassmannian K`. -/
instance instSetLike : SetLike (SatoGrassmannian K) K⸨X⸩ where
  coe W := W.toSubmodule
  coe_injective W₁ W₂ h := by ext1; exact SetLike.coe_injective h

/-- Membership in `W.toSubmodule` agrees with `SetLike` membership in `W`. -/
@[simp, grind =] theorem mem_toSubmodule {W : SatoGrassmannian K} {f : K⸨X⸩} :
    f ∈ W.toSubmodule ↔ f ∈ W := Iff.rfl

/-- The underlying set of `W.toSubmodule` equals the `SetLike` carrier of `W`. -/
@[simp, grind =] theorem coe_toSubmodule (W : SatoGrassmannian K) :
    (W.toSubmodule : Set K⸨X⸩) = (W : Set K⸨X⸩) := rfl

variable (K) in
/-- The shifted lattice $U_a = X^a K\llbracket X \rrbracket$ as a point of `SatoGrassmannian K`. -/
noncomputable def ofLattice (a : ℤ) : SatoGrassmannian K where
  toSubmodule := TauCeti.LaurentSeries.lattice K K a
  isSatoSubspace := isSatoSubspace_lattice a

/-- The underlying submodule of `ofLattice K a` is the shifted lattice $U_a$. -/
@[simp, grind =] theorem toSubmodule_ofLattice (a : ℤ) :
    (ofLattice K a).toSubmodule = TauCeti.LaurentSeries.lattice K K a := rfl

/-- Membership in `ofLattice K a` agrees with membership in the shifted lattice $U_a$. -/
@[simp, grind =] theorem mem_ofLattice_iff {a : ℤ} {f : K⸨X⸩} :
    f ∈ ofLattice K a ↔ f ∈ TauCeti.LaurentSeries.lattice K K a := Iff.rfl

/-- `ofLattice K` is injective on integer shift indices. -/
theorem ofLattice_injective : Function.Injective (ofLattice K) := by
  intro a b hab
  have hle₁ : TauCeti.LaurentSeries.lattice K K a ≤ TauCeti.LaurentSeries.lattice K K b := by
    simpa only [toSubmodule_ofLattice] using (congrArg toSubmodule hab).le
  have hle₂ : TauCeti.LaurentSeries.lattice K K b ≤ TauCeti.LaurentSeries.lattice K K a := by
    simpa only [toSubmodule_ofLattice] using (congrArg toSubmodule hab).ge
  exact le_antisymm (TauCeti.LaurentSeries.lattice_le_lattice_iff.mp hle₂)
    (TauCeti.LaurentSeries.lattice_le_lattice_iff.mp hle₁)

/-- Shifted lattices `ofLattice K a` and `ofLattice K b` coincide iff $a = b$. -/
@[simp, grind =] theorem ofLattice_inj {a b : ℤ} : ofLattice K a = ofLattice K b ↔ a = b :=
  ofLattice_injective.eq_iff

variable (K) in
/-- The distinguished basepoint $U_0 = K\llbracket X \rrbracket$ of `SatoGrassmannian K`. -/
noncomputable def basePoint : SatoGrassmannian K := ofLattice K 0

/-- Definitional unfolding of `basePoint K` as `ofLattice K 0`. -/
lemma basePoint_def : basePoint K = ofLattice K 0 := rfl

/-- The underlying submodule of `basePoint K` is the zero-shift lattice $U_0$. -/
@[simp, grind =] theorem toSubmodule_basePoint :
    (basePoint K).toSubmodule = TauCeti.LaurentSeries.lattice K K 0 := rfl

/-- Membership in `basePoint K` agrees with membership in $U_0 = K\llbracket X \rrbracket$. -/
@[simp, grind =] theorem mem_basePoint_iff {f : K⸨X⸩} :
    f ∈ basePoint K ↔ f ∈ TauCeti.LaurentSeries.lattice K K 0 := Iff.rfl

/-- Default basepoint instance on `SatoGrassmannian K`. -/
noncomputable instance instInhabited : Inhabited (SatoGrassmannian K) := ⟨basePoint K⟩

/-- `SatoGrassmannian K` is nontrivial over every field $K$ (`U_0 ≠ U_1`). -/
instance instNontrivial : Nontrivial (SatoGrassmannian K) :=
  ⟨⟨ofLattice K 0, ofLattice K 1, fun h ↦ by have h01 := ofLattice_inj.mp h; omega⟩⟩

/-- The Sato virtual dimension (Fredholm index)
$\mathrm{ind}(W) := \dim_{\mathrm{rel}}(W, U_0) \in \mathbb{Z}$ of $W \in \mathrm{Gr}(K)$. -/
noncomputable def index (W : SatoGrassmannian K) : ℤ :=
  relDim W.toSubmodule (TauCeti.LaurentSeries.lattice K K 0)

/-- Explicit unfolding of `SatoGrassmannian.index` as `relDim W.toSubmodule U₀`. -/
lemma index_def (W : SatoGrassmannian K) :
    W.index = relDim W.toSubmodule (TauCeti.LaurentSeries.lattice K K 0) := rfl

end SatoGrassmannian

/-- The order-profile Maya set
$\mathcal{M}(W) = \{\mathrm{ord}_{\mathbb{Z}}(w) \mid w \in W \setminus \{0\}\} \subseteq
\mathbb{Z}$ of a $K$-subspace $W \subseteq K((X))$. -/
def mayaSet (W : Submodule K K⸨X⸩) : Set ℤ :=
  {n : ℤ | ∃ w ∈ W, w ≠ 0 ∧ w.order = n}

/-- Explicit unfolding of `mayaSet`. -/
lemma mayaSet_def (W : Submodule K K⸨X⸩) :
    mayaSet W = {n : ℤ | ∃ w ∈ W, w ≠ 0 ∧ w.order = n} := rfl

/-- Membership in `mayaSet W` holds iff $n = \mathrm{ord}_{\mathbb{Z}}(w)$ for nonzero $w \in W$. -/
@[simp, grind =] theorem mem_mayaSet_iff {W : Submodule K K⸨X⸩} {n : ℤ} :
    n ∈ mayaSet W ↔ ∃ w ∈ W, w ≠ 0 ∧ w.order = n := Iff.rfl

end Definitions

section CharacterizationsAndCocycle

variable {K : Type*} [Field K]
/-- A $K$-subspace $W \subseteq K((X))$ is open for the valuation topology if and only if it
contains some shifted valuation lattice $U_b$. -/
theorem isOpen_submodule_iff_exists_lattice_le (W : Submodule K K⸨X⸩) :
    IsOpen (W : Set K⸨X⸩) ↔ ∃ b : ℤ, TauCeti.LaurentSeries.lattice K K b ≤ W := by
  refine ⟨fun hopen ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · obtain ⟨b, -, hb⟩ :=
      TauCeti.LaurentSeries.hasBasis_nhds_zero_lattice.mem_iff.mp (hopen.mem_nhds W.zero_mem)
    exact ⟨b, hb⟩
  · exact W.toAddSubgroup.isOpen_of_mem_nhds (g := 0)
      (TauCeti.LaurentSeries.hasBasis_nhds_zero_lattice.mem_iff.mpr ⟨b, trivial, hb⟩)

private lemma finiteDimensional_quotient_lattice_of_upper {W : Submodule K K⸨X⸩} {a : ℤ}
    (b : ℤ) (ha : W ≤ TauCeti.LaurentSeries.lattice K K a) :
    FiniteDimensional K (W ⧸ (TauCeti.LaurentSeries.lattice K K b).comap W.subtype) := by
  have hfin_amb : FiniteDimensional K (TauCeti.LaurentSeries.latticeQuotient K K a b) :=
    inferInstance
  exact finiteDimensional_quotient_comap_mono_left ha hfin_amb

private lemma isCommensurable_lattice_zero_of_isSatoSubspace {W : Submodule K K⸨X⸩}
    (hW : IsSatoSubspace W) :
    IsCommensurable W (TauCeti.LaurentSeries.lattice K K 0) := by
  obtain ⟨a, b, -, hb, ha⟩ := hW
  have hUM_W : TauCeti.LaurentSeries.lattice K K (max b 0) ≤ W :=
    le_trans (TauCeti.LaurentSeries.lattice_antitone (le_max_left b 0)) hb
  have hUM_U0 : TauCeti.LaurentSeries.lattice K K (max b 0) ≤
      TauCeti.LaurentSeries.lattice K K 0 :=
    TauCeti.LaurentSeries.lattice_antitone (le_max_right b 0)
  have hW_Um : W ≤ TauCeti.LaurentSeries.lattice K K (min a 0) :=
    le_trans ha (TauCeti.LaurentSeries.lattice_antitone (min_le_left a 0))
  have hU0_Um : TauCeti.LaurentSeries.lattice K K 0 ≤
      TauCeti.LaurentSeries.lattice K K (min a 0) :=
    TauCeti.LaurentSeries.lattice_antitone (min_le_right a 0)
  exact (relDim_eq_sub_of_le hUM_W hUM_U0
    (finiteDimensional_quotient_lattice_of_upper (max b 0) hW_Um)
    (finiteDimensional_quotient_lattice_of_upper (max b 0) hU0_Um)).1

private lemma exists_lattice_ge_of_finiteDimensional {W : Submodule K K⸨X⸩} {b : ℤ}
    (hfin : FiniteDimensional K (W ⧸ (W ⊓ TauCeti.LaurentSeries.lattice K K 0).comap W.subtype)) :
    ∃ a : ℤ, a ≤ b ∧ W ≤ TauCeti.LaurentSeries.lattice K K a := by
  classical
  let N := (W ⊓ TauCeti.LaurentSeries.lattice K K 0).comap W.subtype
  let Q := W ⧸ N
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K) (M := Q)
  choose rep hrep using fun q : Q ↦ Submodule.Quotient.mk_surjective N q
  let t : Finset ℤ := insert 0 (insert b (s.image fun q ↦ (rep q).val.order))
  have ht_ne : t.Nonempty := Finset.insert_nonempty _ _
  let a : ℤ := t.min' ht_ne
  have ha0 : a ≤ 0 := Finset.min'_le t 0 (Finset.mem_insert_self _ _)
  have hab : a ≤ b := Finset.min'_le t b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  refine ⟨a, hab, fun w hw ↦ ?_⟩
  have hmem : N.mkQ ⟨w, hw⟩ ∈ Submodule.span K (s : Set Q) := by rw [hs]; trivial
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hmem
  have hdiff : w - ∑ q ∈ s, c q • (rep q).val ∈ TauCeti.LaurentSeries.lattice K K 0 := by
    let u : W := ∑ q ∈ s, c q • rep q
    have hmk : N.mkQ u = N.mkQ ⟨w, hw⟩ := by
      rw [← hc, map_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [map_smul, Submodule.mkQ_apply, hrep q]
    change (Submodule.Quotient.mk u : Q) = Submodule.Quotient.mk ⟨w, hw⟩ at hmk
    rw [Submodule.Quotient.eq, Submodule.mem_comap] at hmk
    have hu_coe : (u : K⸨X⸩) = ∑ q ∈ s, c q • (rep q).val := by
      simp only [u, Submodule.coe_sum, Submodule.coe_smul_of_tower]
    have hneg : (⟨w, hw⟩ - u : W).val ∈ TauCeti.LaurentSeries.lattice K K 0 := by
      rw [show (⟨w, hw⟩ - u : W) = -(u - ⟨w, hw⟩) by abel]
      exact ((W ⊓ TauCeti.LaurentSeries.lattice K K 0).neg_mem hmk).2
    simpa only [Submodule.coe_sub, hu_coe] using hneg
  have hsum_mem : ∑ q ∈ s, c q • (rep q).val ∈ TauCeti.LaurentSeries.lattice K K a := by
    refine Submodule.sum_mem _ fun q hq ↦ Submodule.smul_mem _ _ ?_
    have haq : a ≤ (rep q).val.order := Finset.min'_le t _
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq)))
    exact TauCeti.LaurentSeries.mem_lattice_iff.mpr fun n hn ↦
      coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn haq)
  rw [← sub_add_cancel w (∑ q ∈ s, c q • (rep q).val)]
  exact Submodule.add_mem _ (TauCeti.LaurentSeries.lattice_antitone ha0 hdiff) hsum_mem

/-- A $K$-subspace $W \subseteq K((X))$ is a Sato subspace if and only if it contains some lattice
$U_b$ and $W / (W \cap U_0)$ is finite-dimensional over $K$. -/
theorem isSatoSubspace_iff_exists_lattice_le_and_finiteDimensional (W : Submodule K K⸨X⸩) :
    IsSatoSubspace W ↔
      ∃ b : ℤ, TauCeti.LaurentSeries.lattice K K b ≤ W ∧
        FiniteDimensional K
          (W ⧸ (W ⊓ TauCeti.LaurentSeries.lattice K K 0).comap W.subtype) := by
  refine ⟨fun hW ↦ ?_, fun ⟨b, hb, hfin⟩ ↦ ?_⟩
  · have hcomm := isCommensurable_lattice_zero_of_isSatoSubspace hW
    obtain ⟨_, b, -, hb, -⟩ := hW
    exact ⟨b, hb, hcomm.1⟩
  · obtain ⟨a, hab, ha⟩ := exists_lattice_ge_of_finiteDimensional (b := b) hfin
    exact ⟨a, b, hab, hb, ha⟩

/-- A $K$-subspace $W \subseteq K((X))$ is a Sato subspace if and only if it contains some lattice
$U_b$ and is commensurable with $U_0$. -/
theorem isSatoSubspace_iff_exists_lattice_le_and_isCommensurable (W : Submodule K K⸨X⸩) :
    IsSatoSubspace W ↔
      (∃ b : ℤ, TauCeti.LaurentSeries.lattice K K b ≤ W) ∧
        IsCommensurable W (TauCeti.LaurentSeries.lattice K K 0) := by
  refine ⟨fun hW ↦ ?_, fun ⟨⟨b, hb⟩, hcomm⟩ ↦ ?_⟩
  · have hcomm := isCommensurable_lattice_zero_of_isSatoSubspace hW
    obtain ⟨_, b, -, hb, -⟩ := hW
    exact ⟨⟨b, hb⟩, hcomm⟩
  · exact (isSatoSubspace_iff_exists_lattice_le_and_finiteDimensional W).mpr ⟨b, hb, hcomm.1⟩

/-- A $K$-subspace $W \subseteq K((X))$ is a Sato subspace if and only if it is open in the
valuation topology and commensurable with $U_0$. -/
theorem isSatoSubspace_iff_isOpen_and_isCommensurable (W : Submodule K K⸨X⸩) :
    IsSatoSubspace W ↔
      IsOpen (W : Set K⸨X⸩) ∧ IsCommensurable W (TauCeti.LaurentSeries.lattice K K 0) := by
  rw [isSatoSubspace_iff_exists_lattice_le_and_isCommensurable,
    isOpen_submodule_iff_exists_lattice_le]

namespace SatoGrassmannian

/-- Every point of `SatoGrassmannian K` is open in $K((X))$. -/
theorem isOpen (W : SatoGrassmannian K) : IsOpen (W : Set K⸨X⸩) :=
  (isSatoSubspace_iff_isOpen_and_isCommensurable W.toSubmodule).mp W.isSatoSubspace |>.1

/-- Every point of `SatoGrassmannian K` is commensurable with $U_0$. -/
theorem isCommensurable_lattice_zero (W : SatoGrassmannian K) :
    IsCommensurable W.toSubmodule (TauCeti.LaurentSeries.lattice K K 0) :=
  isCommensurable_lattice_zero_of_isSatoSubspace W.isSatoSubspace

/-- Any two points of `SatoGrassmannian K` are mutually commensurable. -/
theorem isCommensurable (W₁ W₂ : SatoGrassmannian K) :
    IsCommensurable W₁.toSubmodule W₂.toSubmodule :=
  (W₁.isCommensurable_lattice_zero).trans (W₂.isCommensurable_lattice_zero).symm

/-- **Chasles cocycle law** on `SatoGrassmannian K`:
$\dim_{\mathrm{rel}}(W_1, W_2) + \dim_{\mathrm{rel}}(W_2, W_3) = \dim_{\mathrm{rel}}(W_1, W_3)$. -/
theorem relDim_cocycle (W₁ W₂ W₃ : SatoGrassmannian K) :
    relDim W₁.toSubmodule W₂.toSubmodule + relDim W₂.toSubmodule W₃.toSubmodule =
      relDim W₁.toSubmodule W₃.toSubmodule :=
  (W₁.isCommensurable W₂).relDim_add_relDim (W₂.isCommensurable W₃)

/-- For all $W_1, W_2 \in \mathrm{Gr}(K)$,
$\dim_{\mathrm{rel}}(W_1, W_2) = \mathrm{ind}(W_1) - \mathrm{ind}(W_2)$. -/
theorem relDim_eq_index_sub_index (W₁ W₂ : SatoGrassmannian K) :
    relDim W₁.toSubmodule W₂.toSubmodule = W₁.index - W₂.index := by
  have hcoc := relDim_cocycle W₁ W₂ (basePoint K)
  rw [index_def, index_def, ← toSubmodule_basePoint]; omega

/-- The relative virtual dimension of any $W \in \mathrm{Gr}(K)$ relative to itself is $0$. -/
@[simp, grind =] theorem relDim_self (W : SatoGrassmannian K) :
    relDim W.toSubmodule W.toSubmodule = 0 := sub_self _

/-- Antisymmetry $\dim_{\mathrm{rel}}(W_2, W_1) = -\dim_{\mathrm{rel}}(W_1, W_2)$ on
`SatoGrassmannian K`. -/
theorem relDim_swap (W₁ W₂ : SatoGrassmannian K) :
    relDim W₂.toSubmodule W₁.toSubmodule = -relDim W₁.toSubmodule W₂.toSubmodule := by
  rw [relDim_eq_index_sub_index, relDim_eq_index_sub_index, neg_sub]

end SatoGrassmannian

end CharacterizationsAndCocycle

end LaurentSeries
