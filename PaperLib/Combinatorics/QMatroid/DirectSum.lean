module

public import PaperLib.Combinatorics.QMatroid.CyclicFlat
public import PaperLib.Combinatorics.QMatroid.Union
public import TauCeti.LinearAlgebra.BilinearForm.Prod

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Direct Sums of Q-Matroids: Flats, Duality, Cyclic Flats, and Associativity

This module develops the structural theory of `QMatroid.directSum` over a division ring or field
`F`: flat and cyclic-flat rank reductions (including quotient-dimension and integer forms), the
orthogonal-sum bilinear form `QMatroid.directSumBilinForm` and duality of direct sums, strict rank
gaps between comparable flats and open spaces, special-subspace permanence, characterization and
lattice isomorphism of cyclic flats of a direct sum, associativity up to linear equivalence, and
concrete non-degenerate witnesses over `ZMod 2`.

## Main declarations

- Flat & cyclic-flat rank formulas: `QMatroid.directSum_rk_le_prod`,
  `QMatroid.directSum_rk_le_add_finrank_map_mkQ_prod`, `QMatroid.exists_isFlat_directSum_rk_eq`,
  `QMatroid.directSum_rk_eq_sInf_isFlat`, `QMatroid.directSum_rk_coe_int_eq_sInf_isFlat`,
  `QMatroid.exists_isCyclicFlat_directSum_rk_eq`, `QMatroid.directSum_rk_eq_sInf_isCyclicFlat`,
  `QMatroid.directSum_rk_coe_int_eq_sInf_isCyclicFlat`,
  `QMatroid.exists_isCyclicFlat_directSum_rk_eq_quot`,
  `QMatroid.directSum_rk_eq_sInf_isCyclicFlat_quot`.
- Orthogonal-sum bilinear form & duality: `QMatroid.directSumBilinForm`,
  `QMatroid.directSumBilinForm_def`, `QMatroid.directSumBilinForm_apply`,
  `QMatroid.directSumBilinForm_isSymm`, `QMatroid.directSumBilinForm_isSymm_iff`,
  `QMatroid.directSumBilinForm_nondegenerate`, `QMatroid.directSumBilinForm_nondegenerate_iff`,
  `QMatroid.directSumBilinForm_orthogonal_prod`, `QMatroid.directSum_dual`.
- Strict rank gaps: `QMatroid.rk_lt_of_isFlat_lt`, `QMatroid.rk_add_finrank_lt_of_lt_isOpen`,
  `QMatroid.rk_lt_and_add_finrank_lt_of_isFlat_lt_isOpen`,
  `QMatroid.rk_sub_pos_and_lt_finrank_sub_of_isFlat_lt_isOpen`,
  `QMatroid.directSum_rk_prod_lt_of_isFlat_lt`,
  `QMatroid.directSum_rk_add_finrank_prod_lt_of_lt_isOpen`,
  `QMatroid.directSum_rk_prod_lt_and_add_finrank_lt_of_isFlat_lt_isOpen`,
  `QMatroid.directSum_rk_prod_sub_pos_and_lt_finrank_sub_of_isFlat_lt_isOpen`.
- Special subspaces, cyclic flats & associativity: `QMatroid.directSum_isIndep_prod_iff`,
  `QMatroid.directSum_isIndep_prod`, `QMatroid.directSum_isCircuit_map_inl_iff`,
  `QMatroid.directSum_isCircuit_map_inl`, `QMatroid.directSum_isCircuit_map_inr_iff`,
  `QMatroid.directSum_isCircuit_map_inr`, `QMatroid.directSum_isFlat_prod_iff`,
  `QMatroid.directSum_isFlat_prod`, `QMatroid.directSum_isOpen_prod`,
  `QMatroid.directSum_isOpen_prod_iff`, `QMatroid.directSum_closure_bot`,
  `QMatroid.directSum_cyc_top`, `QMatroid.directSum_isCyclicFlat_prod`,
  `QMatroid.directSum_isCyclicFlat_prod_iff`, `QMatroid.directSum_isCyclicFlat_iff`,
  `QMatroid.CyclicFlat.directSumOrderIso`,
  `QMatroid.CyclicFlat.directSumOrderIso_apply_fst_carrier`,
  `QMatroid.CyclicFlat.directSumOrderIso_apply_snd_carrier`,
  `QMatroid.CyclicFlat.directSumOrderIso_symm_apply`, `QMatroid.directSum_assoc_comap`,
  `QMatroid.directSumAssocEquiv`, `QMatroid.directSumAssocEquiv_toLinearEquiv`,
  `QMatroid.directSum_assoc_isEquiv`.

## References

* Heide Gluesing-Luerssen, Benjamin Jany, *Decompositions of q-Matroids Using Cyclic Flats*,
  arXiv:2302.02260 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Submodule

namespace QMatroid

/-! ### Private Helpers -/

private lemma sInf_image_eq_of_exists_and_le {α : Type*} {f : α → ℕ} {s : Set α} {n : ℕ}
    (hex : ∃ a ∈ s, n = f a) (hle : ∀ a ∈ s, n ≤ f a) : n = sInf (f '' s) := by
  rcases hex with ⟨a, ha, hEq⟩
  refine le_antisymm (le_csInf ⟨f a, a, ha, rfl⟩ ?_) (Nat.sInf_le ⟨a, ha, hEq.symm⟩)
  rintro _ ⟨b, hb, rfl⟩; exact hle b hb

private lemma coe_nat_sInf_eq_add_sInf_int {α : Type*} {s : Set α} (c : ℕ) (g d : α → ℕ)
    (hd : ∀ a ∈ s, d a ≤ c) (hs : s.Nonempty) :
    ((sInf ((fun a ↦ g a + (c - d a)) '' s) : ℕ) : ℤ) =
      c + sInf ((fun a ↦ (g a : ℤ) - d a) '' s) := by
  obtain ⟨a₀, ha₀, hEq⟩ := Nat.sInf_mem (hs.image fun a ↦ g a + (c - d a))
  dsimp only at hEq; have hle0 := hd a₀ ha₀
  have hlb : ∀ z ∈ (fun a ↦ (g a : ℤ) - d a) '' s, (g a₀ : ℤ) - d a₀ ≤ z := by
    rintro _ ⟨a, ha, rfl⟩
    have hle := Nat.sInf_le (s := (fun b ↦ g b + (c - d b)) '' s) ⟨a, ha, rfl⟩
    have hda := hd a ha; dsimp only at hle ⊢; omega
  have hsInf : sInf ((fun a ↦ (g a : ℤ) - d a) '' s) = (g a₀ : ℤ) - d a₀ :=
    le_antisymm (csInf_le ⟨_, hlb⟩ ⟨a₀, ha₀, rfl⟩) (le_csInf ⟨_, ⟨a₀, ha₀, rfl⟩⟩ hlb)
  rw [hsInf, ← hEq]; omega

private lemma finrank_submodule_prod {F E₁ E₂ : Type*} [DivisionRing F]
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    (V₁ : Submodule F E₁) (V₂ : Submodule F E₂) :
    Module.finrank F ↥(V₁.prod V₂) = Module.finrank F V₁ + Module.finrank F V₂ :=
  (V₁.prodEquiv V₂).finrank_eq.trans (Module.finrank_prod (R := F))

private lemma finrank_sup_map_mkQ_add_finrank_inf {F E : Type*} [DivisionRing F]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (V Z : Submodule F E) :
    Module.finrank F ↥((V ⊔ Z).map Z.mkQ) + Module.finrank F ↥(Z ⊓ V) = Module.finrank F V := by
  let f : ↥(V ⊔ Z) →ₗ[F] E ⧸ Z := Z.mkQ.comp (V ⊔ Z).subtype
  have hrange : LinearMap.range f = (V ⊔ Z).map Z.mkQ := by
    ext q; simp only [f, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
      Submodule.mem_map, Subtype.exists]
    exact exists_congr fun _ ↦ ⟨fun ⟨ha, h⟩ ↦ ⟨ha, h⟩, fun ⟨ha, h⟩ ↦ ⟨ha, h⟩⟩
  have hker : (LinearMap.ker f).map (V ⊔ Z).subtype = Z := by
    ext x; simp only [f, Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Subtype.exists]
    exact ⟨fun ⟨_, _, hxZ, hax⟩ ↦ hax ▸ hxZ, fun hxZ ↦ ⟨x, mem_sup_right hxZ, hxZ, rfl⟩⟩
  have hker_dim : Module.finrank F (LinearMap.ker f) = Module.finrank F Z :=
    (Submodule.equivMapOfInjective _ (V ⊔ Z).injective_subtype _).finrank_eq.trans
      (congrArg (fun S : Submodule F E ↦ Module.finrank F S) hker)
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker_dim] at hdim
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq V Z; rw [inf_comm] at hmod; omega

private lemma exists_le_le_finrank_add_one_eq {F E : Type*} [DivisionRing F]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    {A B : Submodule F E} (hAB : A < B) :
    ∃ D : Submodule F E, A ≤ D ∧ D ≤ B ∧ Module.finrank F D + 1 = Module.finrank F B := by
  obtain ⟨T', hT'⟩ := Submodule.exists_isCompl (A.comap B.subtype)
  have hdimA : Module.finrank F (A.comap B.subtype) = Module.finrank F A :=
    (Submodule.comapSubtypeEquivOfLe hAB.le).finrank_eq
  have hdimB := Submodule.finrank_sup_add_finrank_inf_eq (A.comap B.subtype) T'
  rw [hT'.sup_eq_top, hT'.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdimA] at hdimB
  have hlt := Submodule.finrank_lt_finrank_of_lt hAB
  obtain ⟨U', hU'T', hdimU'⟩ :=
    Submodule.exists_le_and_finrank_eq T' (by omega : Module.finrank F T' - 1 ≤ Module.finrank F T')
  have hinf' : A.comap B.subtype ⊓ U' = ⊥ :=
    eq_bot_iff.mpr fun _ hx ↦ hT'.inf_eq_bot ▸ (⟨hx.1, hU'T' hx.2⟩ : _ ∈ A.comap B.subtype ⊓ T')
  have hdimD' := Submodule.finrank_sup_add_finrank_inf_eq (A.comap B.subtype) U'
  rw [hinf', finrank_bot, add_zero, hdimA, hdimU'] at hdimD'
  refine ⟨(A.comap B.subtype ⊔ U').map B.subtype, fun a ha ↦ ⟨⟨a, hAB.le ha⟩, mem_sup_left ha, rfl⟩,
    map_subtype_le B _, ?_⟩
  rw [← (Submodule.equivMapOfInjective B.subtype B.injective_subtype _).finrank_eq]; omega

private lemma prod_lt_prod_elim {F E₁ E₂ : Type*} [DivisionRing F]
    [AddCommGroup E₁] [Module F E₁] [AddCommGroup E₂] [Module F E₂]
    {A₁ B₁ : Submodule F E₁} {A₂ B₂ : Submodule F E₂} (h : A₁.prod A₂ < B₁.prod B₂) :
    A₁ ≤ B₁ ∧ A₂ ≤ B₂ ∧ (A₁ < B₁ ∨ A₂ < B₂) := by
  have h1 : A₁ ≤ B₁ := by
    simpa [Submodule.prod_map_fst] using Submodule.map_mono (f := LinearMap.fst F E₁ E₂) h.le
  have h2 : A₂ ≤ B₂ := by
    simpa [Submodule.prod_map_snd] using Submodule.map_mono (f := LinearMap.snd F E₁ E₂) h.le
  exact ⟨h1, h2, if h1eq : A₁ = B₁ then Or.inr (lt_of_le_of_ne h2 fun h2eq ↦
    h.ne (by rw [h1eq, h2eq])) else Or.inl (lt_of_le_of_ne h1 h1eq)⟩

/-! ### 1. Flat and Cyclic-Flat Rank Formulas for Direct Sums -/

section FlatRank

variable {F E₁ E₂ : Type*} [DivisionRing F]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

/-- Split-subspace upper bound for the direct-sum rank function. -/
theorem directSum_rk_le_prod (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (V : Submodule F (E₁ × E₂)) (X₁ : Submodule F E₁) (X₂ : Submodule F E₂) :
    (M₁.directSum M₂).rk V ≤
      M₁.rk X₁ + M₂.rk X₂ + (Module.finrank F V - Module.finrank F ↥(X₁.prod X₂ ⊓ V)) := by
  rw [directSum_rk_eq_sInf_prod]; exact Nat.sInf_le ⟨(X₁, X₂), Set.mem_univ _, rfl⟩

/-- Quotient-dimension upper bound for the direct-sum rank function at any split subspace. -/
theorem directSum_rk_le_add_finrank_map_mkQ_prod (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (V : Submodule F (E₁ × E₂)) (X₁ : Submodule F E₁) (X₂ : Submodule F E₂) :
    (M₁.directSum M₂).rk V ≤ (M₁.directSum M₂).rk (X₁.prod X₂) +
      Module.finrank F ↥((V ⊔ X₁.prod X₂).map (X₁.prod X₂).mkQ) := by
  have := M₁.directSum_rk_le_prod M₂ V X₁ X₂
  have := finrank_sup_map_mkQ_add_finrank_inf V (X₁.prod X₂)
  rw [directSum_rk_prod]; omega

/-- Attainment of the direct-sum rank formula at a pair of flats `F₁, F₂`. -/
theorem exists_isFlat_directSum_rk_eq (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (V : Submodule F (E₁ × E₂)) :
    ∃ F₁ F₂, M₁.IsFlat F₁ ∧ M₂.IsFlat F₂ ∧ (M₁.directSum M₂).rk V =
      M₁.rk F₁ + M₂.rk F₂ + (Module.finrank F V - Module.finrank F ↥(F₁.prod F₂ ⊓ V)) := by
  obtain ⟨p, hpeq⟩ := M₁.exists_prod_directSum_rk_eq M₂ V
  have hle := M₁.directSum_rk_le_prod M₂ V (M₁.closure p.1) (M₂.closure p.2)
  have := Submodule.finrank_mono (inf_le_inf_right V
    (Submodule.prod_mono (M₁.le_closure p.1) (M₂.le_closure p.2)))
  rw [M₁.rk_closure, M₂.rk_closure] at hle
  exact ⟨M₁.closure p.1, M₂.closure p.2, M₁.isFlat_closure p.1, M₂.isFlat_closure p.2,
    by rw [M₁.rk_closure, M₂.rk_closure]; omega⟩

/-- Flat-restricted `sInf` rank formula for `M₁.directSum M₂` over any division ring. -/
theorem directSum_rk_eq_sInf_isFlat (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (V : Submodule F (E₁ × E₂)) :
    (M₁.directSum M₂).rk V =
      sInf ((fun p : Submodule F E₁ × Submodule F E₂ ↦
        M₁.rk p.1 + M₂.rk p.2 +
          (Module.finrank F V - Module.finrank F ↥(p.1.prod p.2 ⊓ V))) ''
        {p | M₁.IsFlat p.1 ∧ M₂.IsFlat p.2}) :=
  let ⟨F₁, F₂, hF₁, hF₂, hEq⟩ := M₁.exists_isFlat_directSum_rk_eq M₂ V
  sInf_image_eq_of_exists_and_le ⟨(F₁, F₂), ⟨hF₁, hF₂⟩, hEq⟩
    fun p _ ↦ M₁.directSum_rk_le_prod M₂ V p.1 p.2

/-- Integer-valued flat-restricted rank formula for `M₁.directSum M₂`. -/
theorem directSum_rk_coe_int_eq_sInf_isFlat (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (V : Submodule F (E₁ × E₂)) :
    ((M₁.directSum M₂).rk V : ℤ) = Module.finrank F V +
      sInf ((fun p : Submodule F E₁ × Submodule F E₂ ↦
        (M₁.rk p.1 : ℤ) + M₂.rk p.2 - Module.finrank F ↥(p.1.prod p.2 ⊓ V)) ''
        {p | M₁.IsFlat p.1 ∧ M₂.IsFlat p.2}) := by
  rw [directSum_rk_eq_sInf_isFlat]
  simpa only [Nat.cast_add] using coe_nat_sInf_eq_add_sInf_int
    (s := {p : Submodule F E₁ × Submodule F E₂ | M₁.IsFlat p.1 ∧ M₂.IsFlat p.2})
    (Module.finrank F V) (fun p ↦ M₁.rk p.1 + M₂.rk p.2)
    (fun p ↦ Module.finrank F ↥(p.1.prod p.2 ⊓ V)) (fun _ _ ↦ Submodule.finrank_mono inf_le_right)
    ⟨(⊤, ⊤), M₁.isFlat_top, M₂.isFlat_top⟩

end FlatRank

section CyclicFlatRank

variable {F E₁ E₂ : Type*} [Field F]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

/-- Attainment of the direct-sum rank formula at a pair of cyclic flats `Z₁, Z₂`. -/
theorem exists_isCyclicFlat_directSum_rk_eq (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (V : Submodule F (E₁ × E₂)) :
    ∃ Z₁ Z₂, M₁.IsCyclicFlat Z₁ ∧ M₂.IsCyclicFlat Z₂ ∧
      (M₁.directSum M₂).rk V =
        M₁.rk Z₁ + M₂.rk Z₂ + (Module.finrank F V - Module.finrank F ↥(Z₁.prod Z₂ ⊓ V)) := by
  obtain ⟨F₁, F₂, hF₁, hF₂, hFeq⟩ := M₁.exists_isFlat_directSum_rk_eq M₂ V
  have := M₁.rk_add_finrank_cyc F₁; have := M₂.rk_add_finrank_cyc F₂
  have := Submodule.finrank_mono (sup_le_sup_right
    (Submodule.prod_mono (M₁.cyc_le F₁) (M₂.cyc_le F₂)) V)
  have := Submodule.finrank_sup_add_finrank_inf_eq (F₁.prod F₂) V
  have := Submodule.finrank_sup_add_finrank_inf_eq ((M₁.cyc F₁).prod (M₂.cyc F₂)) V
  have := finrank_submodule_prod F₁ F₂; have := finrank_submodule_prod (M₁.cyc F₁) (M₂.cyc F₂)
  have := Submodule.finrank_mono (inf_le_right : F₁.prod F₂ ⊓ V ≤ V)
  have := Submodule.finrank_mono (inf_le_right : (M₁.cyc F₁).prod (M₂.cyc F₂) ⊓ V ≤ V)
  have := M₁.directSum_rk_le_prod M₂ V (M₁.cyc F₁) (M₂.cyc F₂)
  exact ⟨M₁.cyc F₁, M₂.cyc F₂, ⟨hF₁.isFlat_cyc, M₁.isOpen_cyc F₁⟩,
    ⟨hF₂.isFlat_cyc, M₂.isOpen_cyc F₂⟩, by omega⟩

/-- Cyclic-flat `sInf` rank formula for `M₁.directSum M₂`. -/
theorem directSum_rk_eq_sInf_isCyclicFlat (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (V : Submodule F (E₁ × E₂)) :
    (M₁.directSum M₂).rk V =
      sInf ((fun p : Submodule F E₁ × Submodule F E₂ ↦
        M₁.rk p.1 + M₂.rk p.2 +
          (Module.finrank F V - Module.finrank F ↥(p.1.prod p.2 ⊓ V))) ''
        {p | M₁.IsCyclicFlat p.1 ∧ M₂.IsCyclicFlat p.2}) :=
  let ⟨Z₁, Z₂, hZ₁, hZ₂, hEq⟩ := M₁.exists_isCyclicFlat_directSum_rk_eq M₂ V
  sInf_image_eq_of_exists_and_le ⟨(Z₁, Z₂), ⟨hZ₁, hZ₂⟩, hEq⟩
    fun p _ ↦ M₁.directSum_rk_le_prod M₂ V p.1 p.2

/-- Integer-valued cyclic-flat rank formula for `M₁.directSum M₂`. -/
theorem directSum_rk_coe_int_eq_sInf_isCyclicFlat (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (V : Submodule F (E₁ × E₂)) :
    ((M₁.directSum M₂).rk V : ℤ) = Module.finrank F V +
      sInf ((fun p : Submodule F E₁ × Submodule F E₂ ↦
        (M₁.rk p.1 : ℤ) + M₂.rk p.2 - Module.finrank F ↥(p.1.prod p.2 ⊓ V)) ''
        {p | M₁.IsCyclicFlat p.1 ∧ M₂.IsCyclicFlat p.2}) := by
  rw [directSum_rk_eq_sInf_isCyclicFlat]
  simpa only [Nat.cast_add] using coe_nat_sInf_eq_add_sInf_int
    (s := {p : Submodule F E₁ × Submodule F E₂ | M₁.IsCyclicFlat p.1 ∧ M₂.IsCyclicFlat p.2})
    (Module.finrank F V) (fun p ↦ M₁.rk p.1 + M₂.rk p.2)
    (fun p ↦ Module.finrank F ↥(p.1.prod p.2 ⊓ V)) (fun _ _ ↦ Submodule.finrank_mono inf_le_right)
    ⟨(M₁.closure ⊥, M₂.closure ⊥), ⟨M₁.isFlat_closure ⊥, M₁.isOpen_bot.isOpen_closure⟩,
      ⟨M₂.isFlat_closure ⊥, M₂.isOpen_bot.isOpen_closure⟩⟩

/-- Attainment of the quotient-dimension cyclic-flat rank formula for `M₁.directSum M₂`. -/
theorem exists_isCyclicFlat_directSum_rk_eq_quot (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (V : Submodule F (E₁ × E₂)) :
    ∃ Z₁ Z₂, M₁.IsCyclicFlat Z₁ ∧ M₂.IsCyclicFlat Z₂ ∧
      (M₁.directSum M₂).rk V =
        (M₁.directSum M₂).rk (Z₁.prod Z₂) +
          Module.finrank F ↥((V ⊔ Z₁.prod Z₂).map (Z₁.prod Z₂).mkQ) := by
  obtain ⟨Z₁, Z₂, hZ₁, hZ₂, hEq⟩ := M₁.exists_isCyclicFlat_directSum_rk_eq M₂ V
  have := finrank_sup_map_mkQ_add_finrank_inf V (Z₁.prod Z₂)
  exact ⟨Z₁, Z₂, hZ₁, hZ₂, by rw [directSum_rk_prod]; omega⟩

/-- Quotient-dimension cyclic-flat `sInf` rank formula for `M₁.directSum M₂`. -/
theorem directSum_rk_eq_sInf_isCyclicFlat_quot (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (V : Submodule F (E₁ × E₂)) :
    (M₁.directSum M₂).rk V =
      sInf ((fun p : Submodule F E₁ × Submodule F E₂ ↦
        (M₁.directSum M₂).rk (p.1.prod p.2) +
          Module.finrank F ↥((V ⊔ p.1.prod p.2).map (p.1.prod p.2).mkQ)) ''
        {p | M₁.IsCyclicFlat p.1 ∧ M₂.IsCyclicFlat p.2}) :=
  let ⟨Z₁, Z₂, hZ₁, hZ₂, hEq⟩ := M₁.exists_isCyclicFlat_directSum_rk_eq_quot M₂ V
  sInf_image_eq_of_exists_and_le ⟨(Z₁, Z₂), ⟨hZ₁, hZ₂⟩, hEq⟩
    fun p _ ↦ M₁.directSum_rk_le_add_finrank_map_mkQ_prod M₂ V p.1 p.2

end CyclicFlatRank

/-! ### 2. Orthogonal-Sum Bilinear Form and Duality of Direct Sums -/

section DirectSumBilinForm

variable {F E₁ E₂ : Type*} [CommSemiring F]
  [AddCommMonoid E₁] [Module F E₁] [AddCommMonoid E₂] [Module F E₂]

/-- The orthogonal-sum bilinear form `(x, y) ↦ B₁ x.1 y.1 + B₂ x.2 y.2` on `E₁ × E₂`. -/
def directSumBilinForm (B₁ : LinearMap.BilinForm F E₁) (B₂ : LinearMap.BilinForm F E₂) :
    LinearMap.BilinForm F (E₁ × E₂) := B₁.prod B₂

/-- Unfolded definition of `QMatroid.directSumBilinForm`. -/
theorem directSumBilinForm_def (B₁ : LinearMap.BilinForm F E₁) (B₂ : LinearMap.BilinForm F E₂) :
    directSumBilinForm B₁ B₂ = B₁.prod B₂ := rfl

/-- Pointwise evaluation of `QMatroid.directSumBilinForm`. -/
@[simp, grind =] theorem directSumBilinForm_apply (B₁ : LinearMap.BilinForm F E₁)
    (B₂ : LinearMap.BilinForm F E₂) (x y : E₁ × E₂) :
    directSumBilinForm B₁ B₂ x y = B₁ x.1 y.1 + B₂ x.2 y.2 :=
  LinearMap.BilinForm.prod_apply B₁ B₂ x y

/-- `directSumBilinForm B₁ B₂` is symmetric iff both `B₁` and `B₂` are symmetric. -/
theorem directSumBilinForm_isSymm_iff (B₁ : LinearMap.BilinForm F E₁)
    (B₂ : LinearMap.BilinForm F E₂) : (directSumBilinForm B₁ B₂).IsSymm ↔ B₁.IsSymm ∧ B₂.IsSymm :=
  LinearMap.BilinForm.isSymm_prod_iff

/-- The orthogonal-sum bilinear form of symmetric bilinear forms is symmetric. -/
theorem directSumBilinForm_isSymm {B₁ : LinearMap.BilinForm F E₁} {B₂ : LinearMap.BilinForm F E₂}
    (hB₁ : B₁.IsSymm) (hB₂ : B₂.IsSymm) : (directSumBilinForm B₁ B₂).IsSymm :=
  (directSumBilinForm_isSymm_iff B₁ B₂).mpr ⟨hB₁, hB₂⟩

/-- `directSumBilinForm B₁ B₂` is non-degenerate iff both `B₁` and `B₂` are non-degenerate. -/
theorem directSumBilinForm_nondegenerate_iff (B₁ : LinearMap.BilinForm F E₁)
    (B₂ : LinearMap.BilinForm F E₂) :
    (directSumBilinForm B₁ B₂).Nondegenerate ↔ B₁.Nondegenerate ∧ B₂.Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_prod_iff

/-- The orthogonal-sum bilinear form of non-degenerate bilinear forms is non-degenerate. -/
theorem directSumBilinForm_nondegenerate {B₁ : LinearMap.BilinForm F E₁}
    {B₂ : LinearMap.BilinForm F E₂} (hB₁ : B₁.Nondegenerate) (hB₂ : B₂.Nondegenerate) :
    (directSumBilinForm B₁ B₂).Nondegenerate :=
  (directSumBilinForm_nondegenerate_iff B₁ B₂).mpr ⟨hB₁, hB₂⟩

/-- Orthogonal complement of a product subspace under `directSumBilinForm B₁ B₂`. -/
@[simp] theorem directSumBilinForm_orthogonal_prod (B₁ : LinearMap.BilinForm F E₁)
    (B₂ : LinearMap.BilinForm F E₂) (V₁ : Submodule F E₁) (V₂ : Submodule F E₂) :
    (directSumBilinForm B₁ B₂).orthogonal (V₁.prod V₂) =
      (B₁.orthogonal V₁).prod (B₂.orthogonal V₂) := by
  ext ⟨x₁, x₂⟩
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_prod, directSumBilinForm_apply]
  refine ⟨fun h ↦ ⟨fun v₁ hv₁ ↦ ?_, fun v₂ hv₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ ⟨v₁, v₂⟩ ⟨hv₁, hv₂⟩ ↦ ?_⟩
  · simpa [LinearMap.BilinForm.zero_left] using h (v₁, 0) ⟨hv₁, V₂.zero_mem⟩
  · simpa [LinearMap.BilinForm.zero_left] using h (0, v₂) ⟨V₁.zero_mem, hv₂⟩
  · rw [h₁ v₁ hv₁, h₂ v₂ hv₂, add_zero]

end DirectSumBilinForm

section DirectSumDual

variable {F E₁ E₂ : Type*} [Field F]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

private lemma directSum_dual_term_identity (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (B₁ : LinearMap.BilinForm F E₁) (hB₁ : B₁.Nondegenerate) (hB₁symm : B₁.IsSymm)
    (B₂ : LinearMap.BilinForm F E₂) (hB₂ : B₂.Nondegenerate) (hB₂symm : B₂.IsSymm)
    (hB : (directSumBilinForm B₁ B₂).Nondegenerate)
    (V : Submodule F (E₁ × E₂)) (X₁ : Submodule F E₁) (X₂ : Submodule F E₂) :
    (M₁.dual B₁ hB₁ hB₁symm).rk X₁ + (M₂.dual B₂ hB₂ hB₂symm).rk X₂ +
        (Module.finrank F V - Module.finrank F ↥(X₁.prod X₂ ⊓ V)) + (M₁.directSum M₂).rank =
      Module.finrank F V +
        (M₁.rk (B₁.orthogonal X₁) + M₂.rk (B₂.orthogonal X₂) +
          (Module.finrank F ↥((directSumBilinForm B₁ B₂).orthogonal V) -
            Module.finrank F ↥((B₁.orthogonal X₁).prod (B₂.orthogonal X₂) ⊓
              (directSumBilinForm B₁ B₂).orthogonal V))) := by
  set B := directSumBilinForm B₁ B₂; set X := X₁.prod X₂
  set Y := (B₁.orthogonal X₁).prod (B₂.orthogonal X₂)
  have hY : B.orthogonal X = Y := directSumBilinForm_orthogonal_prod B₁ B₂ X₁ X₂
  have := M₁.dual_rk_add_rank B₁ hB₁ hB₁symm X₁; have := M₂.dual_rk_add_rank B₂ hB₂ hB₂symm X₂
  have := M₁.directSum_rank M₂
  have : Module.finrank F X = Module.finrank F X₁ + Module.finrank F X₂ :=
    finrank_submodule_prod X₁ X₂
  have hoX := B.finrank_orthogonal hB X; have hoXV := B.finrank_orthogonal hB (X ⊓ V)
  have hinf := B.orthogonal_inf hB X V
  have := Submodule.finrank_sup_add_finrank_inf_eq Y (B.orthogonal V)
  rw [hY] at hoX hinf; rw [hinf] at hoXV
  have := Submodule.finrank_le X; have := Submodule.finrank_le (X ⊓ V)
  have := Submodule.finrank_mono (inf_le_right : X ⊓ V ≤ V)
  have := Submodule.finrank_mono (inf_le_right : Y ⊓ B.orthogonal V ≤ B.orthogonal V); omega

/-- Duality of direct sums: `(M₁.directSum M₂).dual (directSumBilinForm B₁ B₂)` equals
`(M₁.dual B₁).directSum (M₂.dual B₂)`. -/
theorem directSum_dual (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (B₁ : LinearMap.BilinForm F E₁) (hB₁ : B₁.Nondegenerate) (hB₁symm : B₁.IsSymm)
    (B₂ : LinearMap.BilinForm F E₂) (hB₂ : B₂.Nondegenerate) (hB₂symm : B₂.IsSymm)
    (hB : (directSumBilinForm B₁ B₂).Nondegenerate :=
      directSumBilinForm_nondegenerate hB₁ hB₂)
    (hBsymm : (directSumBilinForm B₁ B₂).IsSymm :=
      directSumBilinForm_isSymm hB₁symm hB₂symm) :
    (M₁.directSum M₂).dual (directSumBilinForm B₁ B₂) hB hBsymm =
      (M₁.dual B₁ hB₁ hB₁symm).directSum (M₂.dual B₂ hB₂ hB₂symm) := by
  refine ext_rk fun V ↦ le_antisymm ?_ ?_
  · obtain ⟨⟨X₁, X₂⟩, hEq⟩ :=
      (M₁.dual B₁ hB₁ hB₁symm).exists_prod_directSum_rk_eq (M₂.dual B₂ hB₂ hB₂symm) V
    dsimp only at hEq
    have := directSum_dual_term_identity M₁ M₂ B₁ hB₁ hB₁symm B₂ hB₂ hB₂symm hB V X₁ X₂
    have := (M₁.directSum M₂).dual_rk_add_rank (directSumBilinForm B₁ B₂) hB hBsymm V
    have := M₁.directSum_rk_le_prod M₂ ((directSumBilinForm B₁ B₂).orthogonal V)
      (B₁.orthogonal X₁) (B₂.orthogonal X₂); omega
  · obtain ⟨⟨Y₁, Y₂⟩, hEq⟩ :=
      M₁.exists_prod_directSum_rk_eq M₂ ((directSumBilinForm B₁ B₂).orthogonal V)
    dsimp only at hEq
    have hid := directSum_dual_term_identity M₁ M₂ B₁ hB₁ hB₁symm B₂ hB₂ hB₂symm hB V
      (B₁.orthogonal Y₁) (B₂.orthogonal Y₂)
    rw [B₁.orthogonal_orthogonal hB₁ hB₁symm.isRefl,
      B₂.orthogonal_orthogonal hB₂ hB₂symm.isRefl] at hid
    have := (M₁.directSum M₂).dual_rk_add_rank (directSumBilinForm B₁ B₂) hB hBsymm V
    have := (M₁.dual B₁ hB₁ hB₁symm).directSum_rk_le_prod (M₂.dual B₂ hB₂ hB₂symm) V
      (B₁.orthogonal Y₁) (B₂.orthogonal Y₂); omega

end DirectSumDual

/-! ### 3. Strict Rank Gap Between Flats and Open Spaces -/

section RankGapDivRing

variable {F E E₁ E₂ : Type*} [DivisionRing F]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

/-- Any subspace strictly containing a flat has strictly larger rank. -/
theorem rk_lt_of_isFlat_lt {M : QMatroid F E} {F₀ V : Submodule F E}
    (hF : M.IsFlat F₀) (hFV : F₀ < V) : M.rk F₀ < M.rk V := by
  obtain ⟨x, hxV, hxF⟩ := not_le_iff_exists_mem_notMem.mp hFV.not_ge
  exact (hF x hxF).trans_le (M.rk_mono (sup_le hFV.le
    (span_le.mpr (Set.singleton_subset_iff.mpr hxV))))

/-- Direct-sum lower rank gap for split subspaces strictly containing a product of flats. -/
theorem directSum_rk_prod_lt_of_isFlat_lt (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    {F₁ V₁ : Submodule F E₁} {F₂ V₂ : Submodule F E₂}
    (hF₁ : M₁.IsFlat F₁) (hF₂ : M₂.IsFlat F₂) (hFV : F₁.prod F₂ < V₁.prod V₂) :
    (M₁.directSum M₂).rk (F₁.prod F₂) < (M₁.directSum M₂).rk (V₁.prod V₂) := by
  rw [directSum_rk_prod, directSum_rk_prod]
  obtain ⟨h1, h2, hlt1 | hlt2⟩ := prod_lt_prod_elim hFV
  · have := rk_lt_of_isFlat_lt hF₁ hlt1; have := M₂.rk_mono h2; omega
  · have := M₁.rk_mono h1; have := rk_lt_of_isFlat_lt hF₂ hlt2; omega

end RankGapDivRing

section RankGapField

variable {F E E₁ E₂ : Type*} [Field F]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

/-- Strict nullity increase into an open space: `M.rk O + finrank F V < M.rk V + finrank F O`. -/
theorem rk_add_finrank_lt_of_lt_isOpen {M : QMatroid F E} {V O : Submodule F E}
    (hO : M.IsOpen O) (hVO : V < O) :
    M.rk O + Module.finrank F V < M.rk V + Module.finrank F O := by
  obtain ⟨D, hVD, hDO, hdimD⟩ := exists_le_le_finrank_add_one_eq hVO
  have := (M.isOpen_iff_forall_codim_one O).mp hO D hDO hdimD
  have := M.rk_sub_le_rk_sup_add_finrank hVD; omega

/-- Truncation-free strict rank gap between a flat `F₀` and an open space `O` with `F₀ < O`. -/
theorem rk_lt_and_add_finrank_lt_of_isFlat_lt_isOpen {M : QMatroid F E} {F₀ O : Submodule F E}
    (hF : M.IsFlat F₀) (hO : M.IsOpen O) (hFO : F₀ < O) :
    M.rk F₀ < M.rk O ∧ M.rk O + Module.finrank F F₀ < M.rk F₀ + Module.finrank F O :=
  ⟨rk_lt_of_isFlat_lt hF hFO, rk_add_finrank_lt_of_lt_isOpen hO hFO⟩

/-- Subtraction form of the strict rank gap: `0 < M.rk O - M.rk F₀ < finrank F O - finrank F F₀`. -/
theorem rk_sub_pos_and_lt_finrank_sub_of_isFlat_lt_isOpen {M : QMatroid F E} {F₀ O : Submodule F E}
    (hF : M.IsFlat F₀) (hO : M.IsOpen O) (hFO : F₀ < O) :
    0 < M.rk O - M.rk F₀ ∧ M.rk O - M.rk F₀ < Module.finrank F O - Module.finrank F F₀ := by
  obtain ⟨hlo, hhi⟩ := rk_lt_and_add_finrank_lt_of_isFlat_lt_isOpen hF hO hFO
  have := Submodule.finrank_mono hFO.le; omega

/-- Direct-sum upper rank gap for split subspaces strictly contained in a product of open spaces. -/
theorem directSum_rk_add_finrank_prod_lt_of_lt_isOpen (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    {V₁ O₁ : Submodule F E₁} {V₂ O₂ : Submodule F E₂}
    (hO₁ : M₁.IsOpen O₁) (hO₂ : M₂.IsOpen O₂) (hVO : V₁.prod V₂ < O₁.prod O₂) :
    (M₁.directSum M₂).rk (O₁.prod O₂) + Module.finrank F ↥(V₁.prod V₂) <
      (M₁.directSum M₂).rk (V₁.prod V₂) + Module.finrank F ↥(O₁.prod O₂) := by
  rw [directSum_rk_prod, directSum_rk_prod, finrank_submodule_prod, finrank_submodule_prod]
  obtain ⟨h1, h2, hlt1 | hlt2⟩ := prod_lt_prod_elim hVO
  · have := rk_add_finrank_lt_of_lt_isOpen hO₁ hlt1
    have := M₂.rk_sub_le_rk_sup_add_finrank h2; omega
  · have := M₁.rk_sub_le_rk_sup_add_finrank h1
    have := rk_add_finrank_lt_of_lt_isOpen hO₂ hlt2; omega

/-- Truncation-free direct-sum strict rank gap for `F₁.prod F₂ < O₁.prod O₂`. -/
theorem directSum_rk_prod_lt_and_add_finrank_lt_of_isFlat_lt_isOpen
    (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    {F₁ O₁ : Submodule F E₁} {F₂ O₂ : Submodule F E₂}
    (hF₁ : M₁.IsFlat F₁) (hF₂ : M₂.IsFlat F₂) (hO₁ : M₁.IsOpen O₁) (hO₂ : M₂.IsOpen O₂)
    (hFO : F₁.prod F₂ < O₁.prod O₂) :
    (M₁.directSum M₂).rk (F₁.prod F₂) < (M₁.directSum M₂).rk (O₁.prod O₂) ∧
      (M₁.directSum M₂).rk (O₁.prod O₂) + Module.finrank F ↥(F₁.prod F₂) <
        (M₁.directSum M₂).rk (F₁.prod F₂) + Module.finrank F ↥(O₁.prod O₂) :=
  ⟨M₁.directSum_rk_prod_lt_of_isFlat_lt M₂ hF₁ hF₂ hFO,
    M₁.directSum_rk_add_finrank_prod_lt_of_lt_isOpen M₂ hO₁ hO₂ hFO⟩

/-- Subtraction form of the direct-sum strict rank gap for `F₁.prod F₂ < O₁.prod O₂`. -/
theorem directSum_rk_prod_sub_pos_and_lt_finrank_sub_of_isFlat_lt_isOpen
    (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    {F₁ O₁ : Submodule F E₁} {F₂ O₂ : Submodule F E₂}
    (hF₁ : M₁.IsFlat F₁) (hF₂ : M₂.IsFlat F₂) (hO₁ : M₁.IsOpen O₁) (hO₂ : M₂.IsOpen O₂)
    (hFO : F₁.prod F₂ < O₁.prod O₂) :
    0 < (M₁.directSum M₂).rk (O₁.prod O₂) - (M₁.directSum M₂).rk (F₁.prod F₂) ∧
      (M₁.directSum M₂).rk (O₁.prod O₂) - (M₁.directSum M₂).rk (F₁.prod F₂) <
        Module.finrank F ↥(O₁.prod O₂) - Module.finrank F ↥(F₁.prod F₂) := by
  obtain ⟨hlo, hhi⟩ := M₁.directSum_rk_prod_lt_and_add_finrank_lt_of_isFlat_lt_isOpen M₂
    hF₁ hF₂ hO₁ hO₂ hFO
  have := Submodule.finrank_mono hFO.le; omega

end RankGapField

/-! ### 4. Special Subspaces and Cyclic Flats of a Direct Sum -/

section DirectSumSpacesDivRing

variable {F E₁ E₂ : Type*} [DivisionRing F]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

/-- `I₁.prod I₂` is independent in `M₁.directSum M₂` iff `I₁` and `I₂` are independent. -/
theorem directSum_isIndep_prod_iff (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (I₁ : Submodule F E₁) (I₂ : Submodule F E₂) :
    (M₁.directSum M₂).IsIndep (I₁.prod I₂) ↔ M₁.IsIndep I₁ ∧ M₂.IsIndep I₂ := by
  rw [isIndep_def, isIndep_def, isIndep_def, directSum_rk_prod, finrank_submodule_prod]
  have := M₁.rk_le_finrank I₁; have := M₂.rk_le_finrank I₂; omega

/-- The product of independent subspaces is independent in `M₁.directSum M₂`. -/
theorem directSum_isIndep_prod (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    {I₁ : Submodule F E₁} {I₂ : Submodule F E₂} (hI₁ : M₁.IsIndep I₁) (hI₂ : M₂.IsIndep I₂) :
    (M₁.directSum M₂).IsIndep (I₁.prod I₂) :=
  (M₁.directSum_isIndep_prod_iff M₂ I₁ I₂).mpr ⟨hI₁, hI₂⟩

/-- `C₁.map inl` is a circuit of `M₁.directSum M₂` iff `C₁` is a circuit of `M₁`. -/
theorem directSum_isCircuit_map_inl_iff (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (C₁ : Submodule F E₁) :
    (M₁.directSum M₂).IsCircuit (C₁.map (LinearMap.inl F E₁ E₂)) ↔ M₁.IsCircuit C₁ := by
  have heq : C₁.map (LinearMap.inl F E₁ E₂) =
      (C₁.map (Submodule.fstEquiv F E₁ E₂).symm.toLinearMap).map
        (Submodule.fst F E₁ E₂).subtype := by rw [← Submodule.map_comp]; rfl
  rw [heq, ← (M₁.directSum M₂).restrict_isCircuit_iff (Submodule.fst F E₁ E₂)]
  exact (M₁.directSumRestrictFstEquiv M₂).symm.map_isCircuit_iff C₁

/-- Every circuit of `M₁` embeds via `inl` as a circuit of `M₁.directSum M₂`. -/
theorem directSum_isCircuit_map_inl (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    {C₁ : Submodule F E₁} (hC₁ : M₁.IsCircuit C₁) :
    (M₁.directSum M₂).IsCircuit (C₁.map (LinearMap.inl F E₁ E₂)) :=
  (M₁.directSum_isCircuit_map_inl_iff M₂ C₁).mpr hC₁

/-- `C₂.map inr` is a circuit of `M₁.directSum M₂` iff `C₂` is a circuit of `M₂`. -/
theorem directSum_isCircuit_map_inr_iff (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (C₂ : Submodule F E₂) :
    (M₁.directSum M₂).IsCircuit (C₂.map (LinearMap.inr F E₁ E₂)) ↔ M₂.IsCircuit C₂ := by
  have heq : C₂.map (LinearMap.inr F E₁ E₂) =
      (C₂.map (Submodule.sndEquiv F E₁ E₂).symm.toLinearMap).map
        (Submodule.snd F E₁ E₂).subtype := by rw [← Submodule.map_comp]; rfl
  rw [heq, ← (M₁.directSum M₂).restrict_isCircuit_iff (Submodule.snd F E₁ E₂)]
  exact (M₁.directSumRestrictSndEquiv M₂).symm.map_isCircuit_iff C₂

/-- Every circuit of `M₂` embeds via `inr` as a circuit of `M₁.directSum M₂`. -/
theorem directSum_isCircuit_map_inr (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    {C₂ : Submodule F E₂} (hC₂ : M₂.IsCircuit C₂) :
    (M₁.directSum M₂).IsCircuit (C₂.map (LinearMap.inr F E₁ E₂)) :=
  (M₁.directSum_isCircuit_map_inr_iff M₂ C₂).mpr hC₂

private lemma directSum_rk_prod_lt_sup_span_of_notMem_left (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    {F₁ : Submodule F E₁} (F₂ : Submodule F E₂) (hF₁ : M₁.IsFlat F₁)
    {x₁ : E₁} (hx₁ : x₁ ∉ F₁) (x₂ : E₂) :
    (M₁.directSum M₂).rk (F₁.prod F₂) <
      (M₁.directSum M₂).rk (F₁.prod F₂ ⊔ F ∙ (x₁, x₂)) := by
  set U := F₁.prod F₂ ⊔ F ∙ (x₁, x₂); set W := F₁.prod (⊤ : Submodule F E₂)
  have hUW_sup : U ⊔ W = (F₁ ⊔ F ∙ x₁).prod (⊤ : Submodule F E₂) := by
    refine le_antisymm (sup_le (sup_le (Submodule.prod_mono le_sup_left le_top)
      (span_le.mpr (Set.singleton_subset_iff.mpr
        ⟨mem_sup_right (mem_span_singleton_self x₁), Submodule.mem_top⟩)))
      (Submodule.prod_mono le_sup_left le_rfl)) ?_
    rintro ⟨a, b⟩ ⟨ha, -⟩
    rcases mem_sup.mp ha with ⟨f₁, hf₁, z, hz, rfl⟩
    rcases mem_span_singleton.mp hz with ⟨c, rfl⟩
    exact mem_sup.mpr ⟨c • (x₁, x₂), mem_sup_right (smul_mem _ c (mem_span_singleton_self _)),
      (f₁, b - c • x₂), ⟨hf₁, Submodule.mem_top⟩, by simp [add_comm]⟩
  have hUW_inf : U ⊓ W = F₁.prod F₂ := by
    refine le_antisymm ?_ (le_inf le_sup_left (Submodule.prod_mono le_rfl le_top))
    rintro ⟨a, b⟩ ⟨hU, haF₁, -⟩
    rcases mem_sup.mp hU with ⟨⟨f₁, f₂⟩, ⟨hf₁, hf₂⟩, w, hw, heq⟩
    rcases mem_span_singleton.mp hw with ⟨c, rfl⟩
    have ha : f₁ + c • x₁ = a := by simpa using congrArg Prod.fst heq
    have hc0 : c = 0 := by
      by_contra hc
      have hx1' := F₁.smul_mem c⁻¹ (by simpa [← ha] using F₁.sub_mem haF₁ hf₁ : c • x₁ ∈ F₁)
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at hx1'; exact hx₁ hx1'
    subst hc0; simp only [zero_smul, add_zero] at heq; rw [← heq]; exact ⟨hf₁, hf₂⟩
  have hsub := (M₁.directSum M₂).rk_submodular U W
  rw [hUW_sup, hUW_inf, directSum_rk_prod, directSum_rk_prod, directSum_rk_prod] at hsub
  have := hF₁ x₁ hx₁; rw [directSum_rk_prod]; omega

private lemma directSum_isFlat_left_of_prod (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    {F₁ : Submodule F E₁} {F₂ : Submodule F E₂} (hF : (M₁.directSum M₂).IsFlat (F₁.prod F₂)) :
    M₁.IsFlat F₁ := fun x₁ hx₁ ↦ by
  have hsup : F₁.prod F₂ ⊔ F ∙ (x₁, (0 : E₂)) = (F₁ ⊔ F ∙ x₁).prod F₂ := by
    refine le_antisymm (sup_le (Submodule.prod_mono le_sup_left le_rfl)
      (span_le.mpr (Set.singleton_subset_iff.mpr
        ⟨mem_sup_right (mem_span_singleton_self x₁), F₂.zero_mem⟩))) ?_
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    rcases mem_sup.mp ha with ⟨f₁, hf₁, z, hz, rfl⟩
    rcases mem_span_singleton.mp hz with ⟨c, rfl⟩
    exact mem_sup.mpr ⟨(f₁, b), ⟨hf₁, hb⟩, c • (x₁, 0),
      smul_mem _ c (mem_span_singleton_self _), by simp⟩
  have hlt := hF (x₁, 0) fun h ↦ hx₁ h.1
  rw [hsup, directSum_rk_prod, directSum_rk_prod] at hlt; omega

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
private lemma map_prodComm_prod (V₁ : Submodule F E₁) (V₂ : Submodule F E₂) :
    (V₁.prod V₂).map (LinearEquiv.prodComm F E₁ E₂).toLinearMap = V₂.prod V₁ := by
  ext ⟨y, x⟩; simp [Submodule.mem_prod, and_comm]

/-- `F₁.prod F₂` is a flat of `M₁.directSum M₂` iff `F₁` is a flat of `M₁` and `F₂` of `M₂`. -/
theorem directSum_isFlat_prod_iff (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (F₁ : Submodule F E₁) (F₂ : Submodule F E₂) :
    (M₁.directSum M₂).IsFlat (F₁.prod F₂) ↔ M₁.IsFlat F₁ ∧ M₂.IsFlat F₂ := by
  refine ⟨fun hF ↦ ⟨directSum_isFlat_left_of_prod M₁ M₂ hF, ?_⟩, fun ⟨hF₁, hF₂⟩ ⟨x₁, x₂⟩ hx ↦ ?_⟩
  · have hswap := ((M₁.directSumCommEquiv M₂).map_isFlat_iff (F₁.prod F₂)).mpr hF
    rw [show (M₁.directSumCommEquiv M₂).toLinearEquiv = LinearEquiv.prodComm F E₁ E₂ from rfl,
      map_prodComm_prod] at hswap
    exact directSum_isFlat_left_of_prod M₂ M₁ hswap
  · by_cases hx₁ : x₁ ∈ F₁
    · let hcomm := M₁.directSumCommEquiv M₂
      have hmap1 : (F₁.prod F₂).map hcomm.toLinearEquiv.toLinearMap = F₂.prod F₁ :=
        map_prodComm_prod F₁ F₂
      have hmap2 : (F₁.prod F₂ ⊔ F ∙ (x₁, x₂)).map hcomm.toLinearEquiv.toLinearMap =
          F₂.prod F₁ ⊔ F ∙ (x₂, x₁) := by
        rw [Submodule.map_sup, hmap1, Submodule.map_span, Set.image_singleton]; rfl
      rw [← hcomm.map_rk (F₁.prod F₂), ← hcomm.map_rk (F₁.prod F₂ ⊔ F ∙ (x₁, x₂)), hmap1, hmap2]
      exact directSum_rk_prod_lt_sup_span_of_notMem_left M₂ M₁ F₁ hF₂ (fun h2 ↦ hx ⟨hx₁, h2⟩) x₁
    · exact directSum_rk_prod_lt_sup_span_of_notMem_left M₁ M₂ F₂ hF₁ hx₁ x₂

/-- The product of flats is a flat of `M₁.directSum M₂`. -/
theorem directSum_isFlat_prod (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    {F₁ : Submodule F E₁} {F₂ : Submodule F E₂} (hF₁ : M₁.IsFlat F₁) (hF₂ : M₂.IsFlat F₂) :
    (M₁.directSum M₂).IsFlat (F₁.prod F₂) :=
  (M₁.directSum_isFlat_prod_iff M₂ F₁ F₂).mpr ⟨hF₁, hF₂⟩

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
private lemma map_sSup_linearMap {A B : Type*} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] (f : A →ₗ[F] B) (S : Set (Submodule F A)) :
    (sSup S).map f = sSup ((fun C : Submodule F A ↦ C.map f) '' S) := by
  refine le_antisymm ?_ (sSup_le fun _ ⟨C, hC, hEq⟩ ↦ hEq ▸ Submodule.map_mono (le_sSup hC))
  rw [Submodule.map_le_iff_le_comap]
  exact sSup_le fun C hC ↦ (Submodule.map_le_iff_le_comap).mp (le_sSup ⟨C, hC, rfl⟩)

/-- The product of open subspaces is open in `M₁.directSum M₂`. -/
theorem directSum_isOpen_prod (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    {O₁ : Submodule F E₁} {O₂ : Submodule F E₂} (hO₁ : M₁.IsOpen O₁) (hO₂ : M₂.IsOpen O₂) :
    (M₁.directSum M₂).IsOpen (O₁.prod O₂) := by
  rcases hO₁ with ⟨S₁, hS₁, rfl⟩; rcases hO₂ with ⟨S₂, hS₂, rfl⟩
  rw [LinearMap.prod_eq_sup_map]
  refine IsOpen.sup ?_ ?_
  · exact ⟨(·.map (LinearMap.inl F E₁ E₂)) '' S₁,
      fun _ ⟨C, hC, h⟩ ↦ h ▸ M₁.directSum_isCircuit_map_inl M₂ (hS₁ C hC), map_sSup_linearMap _ _⟩
  · exact ⟨(·.map (LinearMap.inr F E₁ E₂)) '' S₂,
      fun _ ⟨C, hC, h⟩ ↦ h ▸ M₁.directSum_isCircuit_map_inr M₂ (hS₂ C hC), map_sSup_linearMap _ _⟩

/-- The product of cyclic flats is a cyclic flat of `M₁.directSum M₂`. -/
theorem directSum_isCyclicFlat_prod (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    {Z₁ : Submodule F E₁} {Z₂ : Submodule F E₂}
    (hZ₁ : M₁.IsCyclicFlat Z₁) (hZ₂ : M₂.IsCyclicFlat Z₂) :
    (M₁.directSum M₂).IsCyclicFlat (Z₁.prod Z₂) :=
  ⟨M₁.directSum_isFlat_prod M₂ hZ₁.isFlat hZ₂.isFlat,
    M₁.directSum_isOpen_prod M₂ hZ₁.isOpen hZ₂.isOpen⟩

/-- The loop space `(M₁.directSum M₂).closure ⊥` equals `(M₁.closure ⊥).prod (M₂.closure ⊥)`. -/
@[simp] theorem directSum_closure_bot (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    (M₁.directSum M₂).closure ⊥ = (M₁.closure ⊥).prod (M₂.closure ⊥) := by
  ext ⟨x₁, x₂⟩
  rw [mem_closure_bot_iff, Submodule.mem_prod, mem_closure_bot_iff, mem_closure_bot_iff]
  refine ⟨fun hrk ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · by_cases hx : (x₁, x₂) = 0
    · rcases Prod.mk_eq_zero.mp hx with ⟨rfl, rfl⟩; simp
    · obtain ⟨⟨X₁, X₂⟩, -, -, hEq⟩ := M₁.exists_prod_le_map_directSum_rk_eq M₂ (F ∙ (x₁, x₂))
      dsimp only at hEq
      have hdim : Module.finrank F (F ∙ (x₁, x₂)) = 1 := finrank_span_singleton hx
      have := (Submodule.finrank_mono (inf_le_right : X₁.prod X₂ ⊓ F ∙ (x₁, x₂) ≤ _)).trans_eq hdim
      have hinf := Submodule.eq_of_le_of_finrank_eq
        (inf_le_right : X₁.prod X₂ ⊓ F ∙ (x₁, x₂) ≤ _) (by omega)
      have hmem : (x₁, x₂) ∈ X₁.prod X₂ := (hinf ▸ mem_span_singleton_self (x₁, x₂)).1
      have := M₁.rk_mono (span_le.mpr (Set.singleton_subset_iff.mpr hmem.1))
      have := M₂.rk_mono (span_le.mpr (Set.singleton_subset_iff.mpr hmem.2))
      exact ⟨by omega, by omega⟩
  · have hle : F ∙ (x₁, x₂) ≤ (F ∙ x₁).prod (F ∙ x₂) := span_le.mpr (Set.singleton_subset_iff.mpr
      ⟨mem_span_singleton_self x₁, mem_span_singleton_self x₂⟩)
    have hrk := (M₁.directSum M₂).rk_mono hle
    rw [directSum_rk_prod, h₁, h₂] at hrk; omega

end DirectSumSpacesDivRing

section DirectSumCyclicFlats

variable {F E₁ E₂ : Type*} [Field F]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

/-- `O₁.prod O₂` is open in `M₁.directSum M₂` iff `O₁` is open in `M₁` and `O₂` in `M₂`. -/
theorem directSum_isOpen_prod_iff (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (O₁ : Submodule F E₁) (O₂ : Submodule F E₂) :
    (M₁.directSum M₂).IsOpen (O₁.prod O₂) ↔ M₁.IsOpen O₁ ∧ M₂.IsOpen O₂ := by
  refine ⟨fun hO ↦ ?_, fun ⟨hO₁, hO₂⟩ ↦ M₁.directSum_isOpen_prod M₂ hO₁ hO₂⟩
  obtain ⟨B₁, hB₁, hB₁symm⟩ := exists_nondegenerate_isSymm_bilinForm F E₁
  obtain ⟨B₂, hB₂, hB₂symm⟩ := exists_nondegenerate_isSymm_bilinForm F E₂
  have hB := directSumBilinForm_nondegenerate hB₁ hB₂
  have hBsymm := directSumBilinForm_isSymm hB₁symm hB₂symm
  rwa [(M₁.directSum M₂).isOpen_iff_dual_isFlat (directSumBilinForm B₁ B₂) hB hBsymm,
    directSumBilinForm_orthogonal_prod,
    M₁.directSum_dual M₂ B₁ hB₁ hB₁symm B₂ hB₂ hB₂symm hB hBsymm,
    directSum_isFlat_prod_iff, ← M₁.isOpen_iff_dual_isFlat B₁ hB₁ hB₁symm,
    ← M₂.isOpen_iff_dual_isFlat B₂ hB₂ hB₂symm] at hO

/-- Cyclic flats of a direct sum: `Z` is a cyclic flat of `M₁.directSum M₂` iff `Z = Z₁.prod Z₂`
for cyclic flats `Z₁` of `M₁` and `Z₂` of `M₂`. -/
theorem directSum_isCyclicFlat_iff (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (Z : Submodule F (E₁ × E₂)) :
    (M₁.directSum M₂).IsCyclicFlat Z ↔
      ∃ Z₁ Z₂, M₁.IsCyclicFlat Z₁ ∧ M₂.IsCyclicFlat Z₂ ∧ Z = Z₁.prod Z₂ := by
  refine ⟨fun hZ ↦ ?_, fun ⟨Z₁, Z₂, hZ₁, hZ₂, h⟩ ↦ h ▸ M₁.directSum_isCyclicFlat_prod M₂ hZ₁ hZ₂⟩
  obtain ⟨Z₁, Z₂, hZ₁, hZ₂, hEq⟩ := M₁.exists_isCyclicFlat_directSum_rk_eq_quot M₂ Z
  set Z' := Z₁.prod Z₂
  have hle : Z ≤ Z' := by
    by_contra hnot
    have hlt : Z ⊓ Z' < Z := lt_of_le_of_ne inf_le_left fun heq ↦ hnot (heq ▸ inf_le_right)
    obtain ⟨D, hinfD, hDZ, hdimD⟩ := exists_le_le_finrank_add_one_eq hlt
    have hDinf : Z' ⊓ D = Z' ⊓ Z :=
      le_antisymm (inf_le_inf_left Z' hDZ) (le_inf inf_le_left (inf_comm Z' Z ▸ hinfD))
    have hqD := finrank_sup_map_mkQ_add_finrank_inf D Z'; rw [hDinf] at hqD
    have := finrank_sup_map_mkQ_add_finrank_inf Z Z'
    have := ((M₁.directSum M₂).isOpen_iff_forall_codim_one Z).mp hZ.isOpen D hDZ hdimD
    have hub : (M₁.directSum M₂).rk D ≤
        (M₁.directSum M₂).rk Z' + Module.finrank F ↥((D ⊔ Z').map Z'.mkQ) :=
      M₁.directSum_rk_le_add_finrank_map_mkQ_prod M₂ D Z₁ Z₂
    omega
  have hq0 : Module.finrank F ↥((Z ⊔ Z').map Z'.mkQ) = 0 := by
    have := finrank_sup_map_mkQ_add_finrank_inf Z Z'; rw [inf_eq_right.mpr hle] at this; omega
  have hge : Z' ≤ Z := fun x hx ↦ by
    by_contra hxZ
    have := hZ.isFlat x hxZ
    have := (M₁.directSum M₂).rk_mono (sup_le hle (span_le.mpr (Set.singleton_subset_iff.mpr hx)))
    omega
  exact ⟨Z₁, Z₂, hZ₁, hZ₂, le_antisymm hle hge⟩

/-- `Z₁.prod Z₂` is a cyclic flat of `M₁.directSum M₂` iff `Z₁` and `Z₂` are cyclic flats. -/
theorem directSum_isCyclicFlat_prod_iff (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (Z₁ : Submodule F E₁) (Z₂ : Submodule F E₂) :
    (M₁.directSum M₂).IsCyclicFlat (Z₁.prod Z₂) ↔ M₁.IsCyclicFlat Z₁ ∧ M₂.IsCyclicFlat Z₂ := by
  rw [isCyclicFlat_def, isCyclicFlat_def, isCyclicFlat_def, directSum_isFlat_prod_iff,
    directSum_isOpen_prod_iff]; tauto

/-- The top cyclic core `(M₁.directSum M₂).cyc ⊤` equals `(M₁.cyc ⊤).prod (M₂.cyc ⊤)`. -/
@[simp] theorem directSum_cyc_top (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    (M₁.directSum M₂).cyc ⊤ = (M₁.cyc ⊤).prod (M₂.cyc ⊤) := by
  refine le_antisymm ?_ ((M₁.directSum_isOpen_prod M₂ (M₁.isOpen_cyc ⊤) (M₂.isOpen_cyc ⊤)).le_cyc
    le_top)
  obtain ⟨Z₁, Z₂, hZ₁, hZ₂, hEq⟩ := (M₁.directSum_isCyclicFlat_iff M₂ _).mp
    ⟨(M₁.directSum M₂).isFlat_top.isFlat_cyc, (M₁.directSum M₂).isOpen_cyc ⊤⟩
  rw [hEq]; exact Submodule.prod_mono (hZ₁.isOpen.le_cyc le_top) (hZ₂.isOpen.le_cyc le_top)

/-- Order isomorphism `(M₁.directSum M₂).CyclicFlat ≃o M₁.CyclicFlat × M₂.CyclicFlat`. -/
def CyclicFlat.directSumOrderIso (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    (M₁.directSum M₂).CyclicFlat ≃o M₁.CyclicFlat × M₂.CyclicFlat where
  toFun Z :=
    (⟨Z.carrier.map (LinearMap.fst F E₁ E₂), by
        obtain ⟨_, _, hZ₁, -, h⟩ := (M₁.directSum_isCyclicFlat_iff M₂ Z.carrier).mp Z.isCyclicFlat
        rwa [h, Submodule.prod_map_fst]⟩,
      ⟨Z.carrier.map (LinearMap.snd F E₁ E₂), by
        obtain ⟨_, _, -, hZ₂, h⟩ := (M₁.directSum_isCyclicFlat_iff M₂ Z.carrier).mp Z.isCyclicFlat
        rwa [h, Submodule.prod_map_snd]⟩)
  invFun p := ⟨p.1.carrier.prod p.2.carrier,
    M₁.directSum_isCyclicFlat_prod M₂ p.1.isCyclicFlat p.2.isCyclicFlat⟩
  left_inv Z := by
    obtain ⟨_, _, -, -, h⟩ := (M₁.directSum_isCyclicFlat_iff M₂ Z.carrier).mp Z.isCyclicFlat
    exact CyclicFlat.carrier_injective (by simp [h])
  right_inv p := by ext x <;> simp
  map_rel_iff' {Z W} := by
    obtain ⟨_, _, -, -, hZ⟩ := (M₁.directSum_isCyclicFlat_iff M₂ Z.carrier).mp Z.isCyclicFlat
    obtain ⟨_, _, -, -, hW⟩ := (M₁.directSum_isCyclicFlat_iff M₂ W.carrier).mp W.isCyclicFlat
    change (Z.carrier.map (LinearMap.fst F E₁ E₂) ≤ W.carrier.map (LinearMap.fst F E₁ E₂) ∧
      Z.carrier.map (LinearMap.snd F E₁ E₂) ≤ W.carrier.map (LinearMap.snd F E₁ E₂)) ↔
      Z.carrier ≤ W.carrier
    rw [hZ, hW, Submodule.prod_map_fst, Submodule.prod_map_fst, Submodule.prod_map_snd,
      Submodule.prod_map_snd]
    exact ⟨fun ⟨h1, h2⟩ ↦ Submodule.prod_mono h1 h2, fun h ↦
      ⟨by simpa [Submodule.prod_map_fst] using Submodule.map_mono (f := LinearMap.fst F E₁ E₂) h,
       by simpa [Submodule.prod_map_snd] using Submodule.map_mono (f := LinearMap.snd F E₁ E₂) h⟩⟩

/-- First-coordinate carrier under `CyclicFlat.directSumOrderIso`. -/
@[simp] theorem CyclicFlat.directSumOrderIso_apply_fst_carrier (M₁ : QMatroid F E₁)
    (M₂ : QMatroid F E₂) (Z : (M₁.directSum M₂).CyclicFlat) :
    (CyclicFlat.directSumOrderIso M₁ M₂ Z).1.carrier = Z.carrier.map (LinearMap.fst F E₁ E₂) := rfl

/-- Second-coordinate carrier under `CyclicFlat.directSumOrderIso`. -/
@[simp] theorem CyclicFlat.directSumOrderIso_apply_snd_carrier (M₁ : QMatroid F E₁)
    (M₂ : QMatroid F E₂) (Z : (M₁.directSum M₂).CyclicFlat) :
    (CyclicFlat.directSumOrderIso M₁ M₂ Z).2.carrier = Z.carrier.map (LinearMap.snd F E₁ E₂) := rfl

/-- Inverse evaluation of `CyclicFlat.directSumOrderIso`. -/
@[simp] theorem CyclicFlat.directSumOrderIso_symm_apply (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (p : M₁.CyclicFlat × M₂.CyclicFlat) :
    (CyclicFlat.directSumOrderIso M₁ M₂).symm p =
      ⟨p.1.carrier.prod p.2.carrier,
        M₁.directSum_isCyclicFlat_prod M₂ p.1.isCyclicFlat p.2.isCyclicFlat⟩ := rfl

end DirectSumCyclicFlats

/-! ### 5. Associativity of Direct Sum -/

section Associativity

variable {F E₁ E₂ E₃ : Type*} [Field F]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
  [AddCommGroup E₃] [Module F E₃] [FiniteDimensional F E₃]

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] [FiniteDimensional F E₃] in
private lemma map_prodAssoc_prod (Z₁ : Submodule F E₁) (Z₂ : Submodule F E₂)
    (Z₃ : Submodule F E₃) :
    ((Z₁.prod Z₂).prod Z₃).map (LinearEquiv.prodAssoc F E₁ E₂ E₃).toLinearMap =
      Z₁.prod (Z₂.prod Z₃) := by
  ext ⟨x₁, x₂, x₃⟩
  simp only [Submodule.mem_map, Submodule.mem_prod, LinearEquiv.coe_toLinearMap,
    LinearEquiv.prodAssoc_apply]
  exact ⟨fun ⟨⟨⟨_, _⟩, _⟩, ⟨⟨ha₁, ha₂⟩, ha₃⟩, hEq⟩ ↦ by
    rcases Prod.mk.inj hEq with ⟨rfl, h23⟩; rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
    exact ⟨ha₁, ha₂, ha₃⟩, fun ⟨hx₁, hx₂, hx₃⟩ ↦ ⟨((x₁, x₂), x₃), ⟨⟨hx₁, hx₂⟩, hx₃⟩, rfl⟩⟩

/-- Pullback form of direct-sum associativity along `LinearEquiv.prodAssoc`. -/
theorem directSum_assoc_comap (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) (M₃ : QMatroid F E₃) :
    (M₁.directSum (M₂.directSum M₃)).comap (LinearEquiv.prodAssoc F E₁ E₂ E₃) =
      (M₁.directSum M₂).directSum M₃ := by
  let e := LinearEquiv.prodAssoc F E₁ E₂ E₃
  refine ext_of_isCyclicFlat (fun Z ↦ ?_) (fun Z hZ ↦ ?_)
  · rw [← (comapEquiv (M₁.directSum (M₂.directSum M₃)) e).map_isCyclicFlat_iff Z,
      directSum_isCyclicFlat_iff, directSum_isCyclicFlat_iff]
    refine ⟨fun ⟨Z₁, Z₂₃, hZ₁, hZ₂₃, hEq⟩ ↦ ?_, fun ⟨Z₁₂, Z₃, hZ₁₂, hZ₃, h⟩ ↦ ?_⟩
    · obtain ⟨Z₂, Z₃, hZ₂, hZ₃, rfl⟩ := (M₂.directSum_isCyclicFlat_iff M₃ Z₂₃).mp hZ₂₃
      exact ⟨Z₁.prod Z₂, Z₃, M₁.directSum_isCyclicFlat_prod M₂ hZ₁ hZ₂, hZ₃,
        Submodule.map_injective_of_injective e.injective
          (hEq.trans (map_prodAssoc_prod Z₁ Z₂ Z₃).symm)⟩
    · subst h; obtain ⟨Z₁, Z₂, hZ₁, hZ₂, rfl⟩ := (M₁.directSum_isCyclicFlat_iff M₂ Z₁₂).mp hZ₁₂
      exact ⟨Z₁, Z₂.prod Z₃, hZ₁, M₂.directSum_isCyclicFlat_prod M₃ hZ₂ hZ₃,
        map_prodAssoc_prod Z₁ Z₂ Z₃⟩
  · rw [← (comapEquiv (M₁.directSum (M₂.directSum M₃)) e).map_isCyclicFlat_iff Z,
      directSum_isCyclicFlat_iff] at hZ
    rcases hZ with ⟨Z₁, Z₂₃, -, hZ₂₃, hEq⟩
    obtain ⟨Z₂, Z₃, -, -, rfl⟩ := (M₂.directSum_isCyclicFlat_iff M₃ Z₂₃).mp hZ₂₃
    have hZeq : Z = (Z₁.prod Z₂).prod Z₃ := Submodule.map_injective_of_injective e.injective
      (hEq.trans (map_prodAssoc_prod Z₁ Z₂ Z₃).symm)
    rw [hZeq, comap_rk_apply, map_prodAssoc_prod, directSum_rk_prod, directSum_rk_prod,
      directSum_rk_prod, directSum_rk_prod, add_assoc]

/-- Bundled associativity equivalence for direct sums via `LinearEquiv.prodAssoc`. -/
def directSumAssocEquiv (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) (M₃ : QMatroid F E₃) :
    ((M₁.directSum M₂).directSum M₃).Equiv (M₁.directSum (M₂.directSum M₃)) where
  toLinearEquiv := LinearEquiv.prodAssoc F E₁ E₂ E₃
  map_rk' V := by
    have h := congrArg (fun M : QMatroid F ((E₁ × E₂) × E₃) ↦ M.rk V)
      (M₁.directSum_assoc_comap M₂ M₃)
    simpa [comap_rk_apply] using h

/-- The underlying linear equivalence of `directSumAssocEquiv` is `LinearEquiv.prodAssoc`. -/
@[simp] theorem directSumAssocEquiv_toLinearEquiv (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (M₃ : QMatroid F E₃) :
    (M₁.directSumAssocEquiv M₂ M₃).toLinearEquiv = LinearEquiv.prodAssoc F E₁ E₂ E₃ := rfl

/-- Associativity of the direct sum up to linear equivalence. -/
theorem directSum_assoc_isEquiv (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) (M₃ : QMatroid F E₃) :
    ((M₁.directSum M₂).directSum M₃).IsEquiv (M₁.directSum (M₂.directSum M₃)) :=
  ⟨M₁.directSumAssocEquiv M₂ M₃⟩

end Associativity

/-! ### 6. Concrete Non-Degenerate Witnesses over `ZMod 2` -/

section Witnesses

private lemma zmod_two_fin2_diag_finrank :
    Module.finrank (ZMod 2)
      ((ZMod 2) ∙ ((![1, 0] : Fin 2 → ZMod 2), (![1, 0] : Fin 2 → ZMod 2))) = 1 :=
  finrank_span_singleton fun h ↦ by have h0 := congrFun (congrArg Prod.fst h) 0; simp at h0

private lemma zmod_two_fin2_uniform_one_isCyclicFlat_iff (Z : Submodule (ZMod 2) (Fin 2 → ZMod 2)) :
    (uniform (ZMod 2) (Fin 2 → ZMod 2) 1).IsCyclicFlat Z ↔ Z = ⊥ ∨ Z = ⊤ :=
  uniform_isCyclicFlat_iff 1 (by decide) (by rw [Module.finrank_fin_fun]; decide) Z

/-- Non-self-dual direct-sum duality witness over `ZMod 2`: the dual of
`uniform ... (Fin 3 → ZMod 2) 1 ⊕ uniform ... (Fin 2 → ZMod 2) 1` equals
`uniform ... (Fin 3 → ZMod 2) 2 ⊕ uniform ... (Fin 2 → ZMod 2) 1`. -/
theorem directSum_uniform_zmod_two_dual :
    let B₁ := stdDotBilinForm (ZMod 2) (Fin 3); let B₂ := stdDotBilinForm (ZMod 2) (Fin 2)
    let hB₁ := stdDotBilinForm_nondegenerate (ZMod 2) (Fin 3)
    let hB₁symm := stdDotBilinForm_isSymm (ZMod 2) (Fin 3)
    let hB₂ := stdDotBilinForm_nondegenerate (ZMod 2) (Fin 2)
    let hB₂symm := stdDotBilinForm_isSymm (ZMod 2) (Fin 2)
    ((uniform (ZMod 2) (Fin 3 → ZMod 2) 1).directSum
      (uniform (ZMod 2) (Fin 2 → ZMod 2) 1)).dual (directSumBilinForm B₁ B₂)
        (directSumBilinForm_nondegenerate hB₁ hB₂) (directSumBilinForm_isSymm hB₁symm hB₂symm) =
      (uniform (ZMod 2) (Fin 3 → ZMod 2) 2).directSum (uniform (ZMod 2) (Fin 2 → ZMod 2) 1) := by
  intro B₁ B₂ hB₁ hB₁symm hB₂ hB₂symm
  rw [directSum_dual _ _ B₁ hB₁ hB₁symm B₂ hB₂ hB₂symm,
    uniform_dual (F := ZMod 2) (E := Fin 3 → ZMod 2) 1 (by rw [Module.finrank_fin_fun]; decide)
      B₁ hB₁ hB₁symm,
    uniform_dual (F := ZMod 2) (E := Fin 2 → ZMod 2) 1 (by rw [Module.finrank_fin_fun]; decide)
      B₂ hB₂ hB₂symm]
  simp only [Module.finrank_fin_fun]

/-- Strict rank-gap witness over `ZMod 2`: in `uniform (ZMod 2) (Fin 3 → ZMod 2) 2`, the flat line
`L = span {![1, 0, 0]}` and open space `⊤` satisfy `0 < rk ⊤ - rk L < finrank ⊤ - finrank L`. -/
theorem uniform_two_zmod_two_rk_gap_line_top :
    let M := uniform (ZMod 2) (Fin 3 → ZMod 2) 2
    let L : Submodule (ZMod 2) (Fin 3 → ZMod 2) := (ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2)
    0 < M.rk ⊤ - M.rk L ∧ M.rk ⊤ - M.rk L <
      Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) -
        Module.finrank (ZMod 2) L := by
  intro M L
  have hdimL : Module.finrank (ZMod 2) L = 1 :=
    finrank_span_singleton fun h ↦ by have h0 := congrFun h 0; simp at h0
  exact rk_sub_pos_and_lt_finrank_sub_of_isFlat_lt_isOpen
    ((uniform_isFlat_iff 2 L).mpr (Or.inr (by rw [hdimL]; decide)))
    ((uniform_isOpen_iff 2 ⊤).mpr (Or.inr (by rw [finrank_top, Module.finrank_fin_fun])))
    (lt_top_iff_ne_top.mpr fun htop ↦ by
      have hdim := congrArg (fun S : Submodule (ZMod 2) (Fin 3 → ZMod 2) ↦
        Module.finrank (ZMod 2) S) htop
      rw [hdimL, finrank_top, Module.finrank_fin_fun] at hdim; omega)

/-- Positive nontrivial cyclic-flat witness: `(⊤ : Submodule ...).prod ⊥` is a proper nonzero cyclic
flat of `uniform (ZMod 2) (Fin 2 → ZMod 2) 1 ⊕ uniform (ZMod 2) (Fin 2 → ZMod 2) 1`. -/
theorem directSum_uniform_one_zmod_two_isCyclicFlat_prod_top_bot :
    ((uniform (ZMod 2) (Fin 2 → ZMod 2) 1).directSum
      (uniform (ZMod 2) (Fin 2 → ZMod 2) 1)).IsCyclicFlat
      ((⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)).prod ⊥) :=
  (uniform (ZMod 2) (Fin 2 → ZMod 2) 1).directSum_isCyclicFlat_prod _
    ((zmod_two_fin2_uniform_one_isCyclicFlat_iff ⊤).mpr (Or.inr rfl))
    ((zmod_two_fin2_uniform_one_isCyclicFlat_iff ⊥).mpr (Or.inl rfl))

/-- Separation witness over `ZMod 2`: in `M = uniform ... (Fin 2 → ZMod 2) 1 ⊕ uniform ... 1`, the
diagonal line `L = span {(![1, 0], ![1, 0])}` is a flat of `M` that is neither a cyclic flat of `M`
nor a product `F₁.prod F₂` of subspaces. -/
theorem directSum_uniform_one_zmod_two_isFlat_and_not_isCyclicFlat_diag :
    let M := (uniform (ZMod 2) (Fin 2 → ZMod 2) 1).directSum (uniform (ZMod 2) (Fin 2 → ZMod 2) 1)
    let L : Submodule (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)) :=
      (ZMod 2) ∙ ((![1, 0] : Fin 2 → ZMod 2), (![1, 0] : Fin 2 → ZMod 2))
    M.IsFlat L ∧ ¬ M.IsCyclicFlat L ∧
      ∀ F₁ F₂ : Submodule (ZMod 2) (Fin 2 → ZMod 2), L ≠ F₁.prod F₂ := by
  intro M L
  have hnot_prod : ∀ F₁ F₂ : Submodule (ZMod 2) (Fin 2 → ZMod 2), L ≠ F₁.prod F₂ := by
    intro F₁ F₂ hEq
    have hmem : ((![1, 0] : Fin 2 → ZMod 2), (![1, 0] : Fin 2 → ZMod 2)) ∈ F₁.prod F₂ :=
      hEq ▸ mem_span_singleton_self _
    rcases mem_span_singleton.mp (hEq.symm ▸ ⟨hmem.1, F₂.zero_mem⟩ :
      ((![1, 0] : Fin 2 → ZMod 2), (0 : Fin 2 → ZMod 2)) ∈ L) with ⟨c, hc⟩
    have hc1 : c * 1 = 1 := by simpa using congrFun (congrArg Prod.fst hc) 0
    have hc2 : c * 1 = 0 := by simpa using congrFun (congrArg Prod.snd hc) 0
    rw [hc1] at hc2; exact one_ne_zero hc2
  refine ⟨fun x hx ↦ ?_, fun hCF ↦ ?_, hnot_prod⟩
  · have hdimLx : Module.finrank (ZMod 2) ↥(L ⊔ (ZMod 2) ∙ x) = 2 := by
      rw [Submodule.finrank_sup_span_singleton hx, zmod_two_fin2_diag_finrank]
    have hrkL : M.rk L = 1 := directSum_uniform_one_zmod_two_rk_diag
    obtain ⟨Z₁, Z₂, hZ₁, hZ₂, hEq⟩ :=
      (uniform (ZMod 2) (Fin 2 → ZMod 2) 1).exists_isCyclicFlat_directSum_rk_eq _ (L ⊔ (ZMod 2) ∙ x)
    have hinf_le : ∀ W : Submodule (ZMod 2) ((Fin 2 → ZMod 2) × (Fin 2 → ZMod 2)),
        ((![1, 0] : Fin 2 → ZMod 2), (![1, 0] : Fin 2 → ZMod 2)) ∉ W →
          Module.finrank (ZMod 2) ↥(W ⊓ (L ⊔ (ZMod 2) ∙ x)) ≤ 1 := fun W hW ↦ by
      by_contra hgt
      have := (Submodule.finrank_mono (inf_le_right : W ⊓ (L ⊔ (ZMod 2) ∙ x) ≤ _)).trans_eq hdimLx
      have heq_inf := Submodule.eq_of_le_of_finrank_eq
        (inf_le_right : W ⊓ (L ⊔ (ZMod 2) ∙ x) ≤ _) (by omega)
      exact hW (heq_inf ▸ mem_sup_left (mem_span_singleton_self _)).1
    have h1 := hinf_le ((⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)).prod ⊥) fun hm ↦ by
      have h0 := congrFun (hm.2 : (![1, 0] : Fin 2 → ZMod 2) = 0) 0; simp at h0
    have h2 := hinf_le ((⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)).prod ⊤) fun hm ↦ by
      have h0 := congrFun (hm.1 : (![1, 0] : Fin 2 → ZMod 2) = 0) 0; simp at h0
    change M.rk (L ⊔ (ZMod 2) ∙ x) = _ at hEq
    rcases (zmod_two_fin2_uniform_one_isCyclicFlat_iff Z₁).mp hZ₁ with rfl | rfl <;>
      rcases (zmod_two_fin2_uniform_one_isCyclicFlat_iff Z₂).mp hZ₂ with rfl | rfl
    · rw [Submodule.prod_bot, bot_inf_eq, finrank_bot, uniform_rk_apply, finrank_bot] at hEq; omega
    · simp only [uniform_rk_apply, finrank_bot, finrank_top, Module.finrank_fin_fun] at hEq; omega
    · simp only [uniform_rk_apply, finrank_bot, finrank_top, Module.finrank_fin_fun] at hEq; omega
    · rw [Submodule.prod_top, top_inf_eq, uniform_rk_apply, finrank_top,
        Module.finrank_fin_fun] at hEq; omega
  · obtain ⟨Z₁, Z₂, -, -, hEq⟩ := (directSum_isCyclicFlat_iff _ _ L).mp hCF
    exact hnot_prod Z₁ Z₂ hEq

/-- Concrete associativity witness over `ZMod 2`: the two triple direct sums of
`uniform (ZMod 2) (Fin 2 → ZMod 2) 1` are linearly equivalent and have rank `3`. -/
theorem directSum_uniform_one_zmod_two_assoc_isEquiv :
    let U := uniform (ZMod 2) (Fin 2 → ZMod 2) 1
    ((U.directSum U).directSum U).IsEquiv (U.directSum (U.directSum U)) ∧
      ((U.directSum U).directSum U).rank = 3 :=
  ⟨(uniform (ZMod 2) (Fin 2 → ZMod 2) 1).directSum_assoc_isEquiv _ _, by
    rw [directSum_rank, directSum_rank, uniform_rank, Module.finrank_fin_fun]; decide⟩

end Witnesses

end QMatroid
