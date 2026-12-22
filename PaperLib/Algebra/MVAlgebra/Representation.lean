module

public import PaperLib.Algebra.MVAlgebra.Free
public import PaperLib.Algebra.MVAlgebra.Hom

import PaperLib.Algebra.MVAlgebra.PolyhedralBound
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Order.ProjIcc

/-!
# McNaughton's Representation Theorem, ℤ-Homeomorphisms, and Projective MV-Algebras

This module develops index-type functoriality for free Chang MV-algebras, proves **McNaughton's
Representation Theorem** identifying `MVAlgebra.FreeMVAlgebra (Fin n)` with
`McNaughton.McNaughtonFun n` for every `n : ℕ` (including `n = 0`), introduces the unit-cube
homeomorphism `McNaughton.unitCubeHomeomorph` together with `ℤ`-maps (`McNaughton.ZMap`),
`ℤ`-retracts (`McNaughton.IsZRetract`), and `ℤ`-homeomorphisms (`McNaughton.ZHomeomorph`) on
`[0, 1]^n`, and characterizes projective MV-algebras (`MVAlgebra.IsProjectiveMV`).

## Main declarations

- `MVAlgebra.FreeMVAlgebra.map`, `equivOfEquiv`, `equivFinOfFintype`: index-type functoriality
  and finite-index reduction for free MV-algebras.
- `MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_surjective`, `toMcNaughtonFun_bijective`,
  `equivMcNaughtonFun`: McNaughton's Representation Theorem for all `n : ℕ` (including `n = 0`).
- `McNaughton.McNaughtonFun.continuous`, `unitCubeEquiv`, `unitCubeHomeomorph`: continuity of
  McNaughton functions and `(Fin n → unitInterval) ≃ₜ McNaughton.unitCube n`.
- `McNaughton.ZMap`, `ZMap.id`, `ZMap.comp`, `ZMap.continuous`, `ZMap.pullbackMVHom`: `ℤ`-maps
  and contravariant pullback MV-homomorphisms.
- `McNaughton.IsZRetract`, `ZHomeomorph`, `ZHomeomorph.toHomeomorph`, `IsZRetract.of_zHomeomorph`,
  `isZRetract_half_unitInterval`, `zHomeomorphHalfUnitInterval`,
  `isZRetract_upper_half_unitInterval`, `not_isZRetract_empty`,
  `not_isZRetract_two_points`: `ℤ`-retracts, `ℤ`-homeomorphisms, invariance, and witnesses.
- `MVAlgebra.IsProjectiveMV`, `FreeMVAlgebra.lift_surjective`, `isProjectiveMV_free`,
  `IsProjectiveMV.lift_univ`, `isProjectiveMV_of_retract_free`,
  `isProjectiveMV_iff_retract_free_self`, `isProjectiveMV_iff_exists_retract_free`,
  `IsProjectiveMV.of_mvEquiv`, `isProjectiveMV_congr`, `isProjectiveMV_free_fin_two`,
  `isProjectiveMV_bool`, `not_isProjectiveMV_punit`, `not_isProjectiveMV_icc_two_int`:
  projective MV-algebras, characterizations, invariance, and separating witnesses.

## References

* Tommaso Flaminio, Sara Ugolini, *Encoding de Finetti's coherence within Lukasiewicz logic and
  MV-algebras*, arXiv:2303.06963 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Section 1: Index-Type Functoriality for Free MV-Algebras -/

namespace MVAlgebra.FreeMVAlgebra

section Functoriality

universe u v w

/-- Functorial action `FreeMVAlgebra α → FreeMVAlgebra β` induced by `f : α → β`. -/
def map {α : Type u} {β : Type v} (f : α → β) :
    MVHom (FreeMVAlgebra α) (FreeMVAlgebra β) := lift (var ∘ f)

/-- Definitional unfolding of `FreeMVAlgebra.map`. -/
theorem map_def {α : Type u} {β : Type v} (f : α → β) : map f = lift (var ∘ f) := rfl

@[simp, grind =] theorem map_var {α : Type u} {β : Type v} (f : α → β) (i : α) :
    map f (var i) = var (f i) := rfl

@[simp, grind =] theorem map_mk {α : Type u} {β : Type v} (f : α → β) (t : MVTerm α) :
    map f (mk t) = mk (t.map f) := by rw [map_def, lift_mk, ← MVTerm.eval_map, eval_var_eq_mk]

@[simp] theorem map_id (α : Type u) :
    map (id : α → α) = MVHom.id (FreeMVAlgebra α) := by ext i; simp

/-- Functoriality of `FreeMVAlgebra.map` under function composition. -/
theorem map_comp {α : Type u} {β : Type v} {γ : Type w} (g : β → γ) (f : α → β) :
    map (g ∘ f) = (map g).comp (map f) := by ext i; simp

/-- Bundled MV-algebra isomorphism `FreeMVAlgebra α ≃_MV FreeMVAlgebra β` induced by `e : α ≃ β`.
-/
def equivOfEquiv {α : Type u} {β : Type v} (e : α ≃ β) :
    MVEquiv (FreeMVAlgebra α) (FreeMVAlgebra β) where
  toFun := map e; invFun := map e.symm
  left_inv x := by
    change (map e.symm).comp (map e) x = x
    rw [← map_comp, show e.symm ∘ e = id from funext e.left_inv, map_id, MVHom.id_apply]
  right_inv y := by
    change (map e).comp (map e.symm) y = y
    rw [← map_comp, show e ∘ e.symm = id from funext e.right_inv, map_id, MVHom.id_apply]
  map_mvZero' := (map e).map_mvZero
  map_mvNeg' := (map e).map_mvNeg
  map_mvAdd' := (map e).map_mvAdd

/-- Definitional unfolding of `FreeMVAlgebra.equivOfEquiv` as an `MVHom`. -/
theorem equivOfEquiv_def {α : Type u} {β : Type v} (e : α ≃ β) :
    (equivOfEquiv e).toMVHom = map e := rfl

@[simp, grind =] theorem equivOfEquiv_apply {α : Type u} {β : Type v} (e : α ≃ β)
    (x : FreeMVAlgebra α) : equivOfEquiv e x = map e x := rfl

@[simp, grind =] theorem equivOfEquiv_symm_apply {α : Type u} {β : Type v} (e : α ≃ β)
    (y : FreeMVAlgebra β) : (equivOfEquiv e).symm y = map e.symm y := rfl

/-- Action of `FreeMVAlgebra.equivOfEquiv e` on a free generator `var i`. -/
theorem equivOfEquiv_var {α : Type u} {β : Type v} (e : α ≃ β) (i : α) :
    equivOfEquiv e (var i) = var (e i) := rfl

@[simp] theorem equivOfEquiv_refl (α : Type u) :
    equivOfEquiv (Equiv.refl α) = MVEquiv.refl (FreeMVAlgebra α) := by ext x; simp

/-- Inverse of `FreeMVAlgebra.equivOfEquiv e` equals `FreeMVAlgebra.equivOfEquiv e.symm`. -/
theorem equivOfEquiv_symm {α : Type u} {β : Type v} (e : α ≃ β) :
    (equivOfEquiv e).symm = equivOfEquiv e.symm := rfl

/-- Composition of `FreeMVAlgebra.equivOfEquiv` is functorial in equivalences. -/
theorem equivOfEquiv_trans {α : Type u} {β : Type v} {γ : Type w} (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    (equivOfEquiv e₁).trans (equivOfEquiv e₂) = equivOfEquiv (e₁.trans e₂) := by
  ext x; simp [map_comp]

/-- Canonical MV-algebra isomorphism `FreeMVAlgebra α ≃_MV FreeMVAlgebra (Fin (Fintype.card α))`
for any `Fintype α`. -/
noncomputable def equivFinOfFintype (α : Type*) [Fintype α] :
    MVEquiv (FreeMVAlgebra α) (FreeMVAlgebra (Fin (Fintype.card α))) :=
  equivOfEquiv (Fintype.equivFin α)

/-- Definitional unfolding of `FreeMVAlgebra.equivFinOfFintype`. -/
theorem equivFinOfFintype_def (α : Type*) [Fintype α] :
    equivFinOfFintype α = equivOfEquiv (Fintype.equivFin α) := rfl

@[simp, grind =] theorem equivFinOfFintype_apply (α : Type*) [Fintype α]
    (x : FreeMVAlgebra α) : equivFinOfFintype α x = map (Fintype.equivFin α) x := rfl

@[simp, grind =] theorem equivFinOfFintype_symm_apply (α : Type*) [Fintype α]
    (y : FreeMVAlgebra (Fin (Fintype.card α))) :
    (equivFinOfFintype α).symm y = map (Fintype.equivFin α).symm y := rfl

end Functoriality

/-! ### Section 2: McNaughton's Representation Theorem for All `n : ℕ` -/

section McNaughtonRepresentation

open McNaughton

private def listMvInf {A : Type*} [MVAlgebra A] : List A → A
  | [] => MVAlgebra.mvOne | a :: l => MVAlgebra.mvInf a (listMvInf l)

private def listMvSup {A : Type*} [MVAlgebra A] : List A → A
  | [] => MVAlgebra.mvZero | a :: l => MVAlgebra.mvSup a (listMvSup l)

private lemma mvHom_listMvInf {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    (φ : MVHom A B) : ∀ l : List A, φ (listMvInf l) = listMvInf (l.map φ)
  | [] => φ.map_mvOne
  | a :: l => by simp only [listMvInf, List.map_cons, φ.map_mvInf, mvHom_listMvInf φ l]

private lemma mvHom_listMvSup {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    (φ : MVHom A B) : ∀ l : List A, φ (listMvSup l) = listMvSup (l.map φ)
  | [] => φ.map_mvZero
  | a :: l => by simp only [listMvSup, List.map_cons, φ.map_mvSup, mvHom_listMvSup φ l]

private lemma mvLe_listMvInf {A : Type*} [MVAlgebra A] {b : A} :
    ∀ {l : List A}, (∀ a ∈ l, MVAlgebra.mvLe b a) → MVAlgebra.mvLe b (listMvInf l)
  | [], _ => MVAlgebra.mvLe_one b
  | a :: _, hb => MVAlgebra.le_mvInf (hb a List.mem_cons_self)
      (mvLe_listMvInf fun u hu ↦ hb u (List.mem_cons_of_mem a hu))

private lemma listMvInf_mvLe_of_mem {A : Type*} [MVAlgebra A] {a : A} :
    ∀ {l : List A}, a ∈ l → MVAlgebra.mvLe (listMvInf l) a
  | [], ha => False.elim (List.not_mem_nil ha)
  | _ :: _, ha => (List.mem_cons.mp ha).elim (fun h ↦ h ▸ MVAlgebra.mvInf_le_left _ _)
      (fun h ↦ MVAlgebra.mvLe_trans (MVAlgebra.mvInf_le_right _ _) (listMvInf_mvLe_of_mem h))

private lemma listMvSup_mvLe {A : Type*} [MVAlgebra A] {b : A} :
    ∀ {l : List A}, (∀ a ∈ l, MVAlgebra.mvLe a b) → MVAlgebra.mvLe (listMvSup l) b
  | [], _ => MVAlgebra.zero_mvLe b
  | a :: _, hb => MVAlgebra.mvSup_le (hb a List.mem_cons_self)
      (listMvSup_mvLe fun u hu ↦ hb u (List.mem_cons_of_mem a hu))

private lemma mvLe_listMvSup_of_mem {A : Type*} [MVAlgebra A] {a : A} :
    ∀ {l : List A}, a ∈ l → MVAlgebra.mvLe a (listMvSup l)
  | [], ha => False.elim (List.not_mem_nil ha)
  | _ :: _, ha => (List.mem_cons.mp ha).elim (fun h ↦ h ▸ MVAlgebra.mvLe_mvSup_left _ _)
      (fun h ↦ MVAlgebra.mvLe_trans (mvLe_listMvSup_of_mem h) (MVAlgebra.mvLe_mvSup_right _ _))

/-- Segment separation lemma: for any McNaughton function `τ` with constituent set `H` and any
points `x, y ∈ unitCube n`, there exists a constituent `h ∈ H` with `τ x ≤ h.evalReal x` and
`h.evalReal y ≤ τ y`. -/
private lemma exists_constituent_le_pair {n : ℕ} {H : Finset (IntAffineForm n)}
    {τ : (Fin n → ℝ) → ℝ} (hτ : IsMcNaughtonWithConstituents H τ)
    {x y : Fin n → ℝ} (hx : x ∈ unitCube n) (hy : y ∈ unitCube n) :
    ∃ h ∈ H, τ x ≤ h.evalReal x ∧ h.evalReal y ≤ τ y := by
  classical
  obtain ⟨cells, hcov, hlin⟩ := hτ.exists_polyhedral_cover
  let cl := Set.projIcc (0 : ℝ) 1 zero_le_one
  let seg (t : ℝ) : Fin n → ℝ := (1 - (cl t : ℝ)) • x + (cl t : ℝ) • y
  have hseg_cont : Continuous seg := by fun_prop
  have hseg_cube (t : ℝ) : seg t ∈ unitCube n :=
    convex_unitCube n hx hy (sub_nonneg.mpr (cl t).property.2) (cl t).property.1
        (sub_add_cancel 1 _)
  have hseg_eval (h : IntAffineForm n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      h.evalReal (seg t) = (1 - t) * h.evalReal x + t * h.evalReal y := by
    dsimp only [seg, cl]; rw [Set.projIcc_of_mem zero_le_one ht]
    exact h.evalReal_affine_combination x y (sub_add_cancel 1 t)
  have hseg0 : seg 0 = x := by dsimp only [seg, cl]; rw [Set.projIcc_left]; simp
  have hseg1 : seg 1 = y := by dsimp only [seg, cl]; rw [Set.projIcc_right]; simp
  have hτ_seg : Continuous (τ ∘ seg) := hτ.1.comp_continuous hseg_cont hseg_cube
  let Hx : Finset (IntAffineForm n) := H.filter (fun h ↦ τ x ≤ h.evalReal x)
  let T : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ ⋃ h ∈ Hx, {t : ℝ | h.evalReal (seg t) ≤ τ (seg t)}
  have h0_T : (0 : ℝ) ∈ T := by
    obtain ⟨h_init, hh_init, hτx⟩ := hτ.2.2 x hx
    refine ⟨⟨le_rfl, zero_le_one⟩, Set.mem_biUnion (Finset.mem_filter.mpr ⟨hh_init, hτx.le⟩) ?_⟩
    rw [Set.mem_ofPred_eq, hseg0]; exact hτx.symm.le
  have hT_bdd : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩
  have hT_cl : IsClosed T := isClosed_Icc.inter
    (isClosed_biUnion_finset fun h _ ↦ isClosed_le (h.continuous_evalReal.comp hseg_cont) hτ_seg)
  let t₀ := sSup T
  have ht₀_T : t₀ ∈ T := hT_cl.csSup_mem ⟨0, h0_T⟩ hT_bdd
  have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := ht₀_T.1
  obtain ⟨h₀, hh₀_Hx, hh₀_le⟩ := Set.mem_iUnion₂.mp ht₀_T.2
  have hτx_le_h₀ : τ x ≤ h₀.evalReal x := (Finset.mem_filter.mp hh₀_Hx).2
  have ht₀_eq_one : t₀ = 1 := by
    by_contra ht₀_ne
    have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_Icc.2 ht₀_ne
    let s (k : ℕ) : ℝ := t₀ + (1 - t₀) / ((k : ℝ) + 1)
    have hs_gt (k : ℕ) : t₀ < s k := by
      have : 0 < (1 - t₀) / ((k : ℝ) + 1) := div_pos (sub_pos.mpr ht₀_lt) (by positivity)
      linarith
    have hs_le (k : ℕ) : s k ≤ 1 := by
      have : (1 - t₀) / ((k : ℝ) + 1) ≤ 1 - t₀ :=
        div_le_self (sub_nonneg.mpr ht₀_lt.le) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      dsimp only [s]; linarith
    choose cell hcell_mem hcell_seg using fun k ↦ Set.mem_iUnion₂.mp (hcov.symm ▸ hseg_cube (s k))
    have : Finite cells := Finset.finite_toSet cells
    obtain ⟨⟨S, hS⟩, hinf⟩ :=
      Finite.exists_infinite_fiber (fun k : ℕ ↦ (⟨cell k, hcell_mem k⟩ : cells))
    have hinf_set : ((fun k : ℕ ↦ (⟨cell k, hcell_mem k⟩ : cells)) ⁻¹' {⟨S, hS⟩}).Infinite :=
      Set.infinite_coe_iff.mp hinf
    obtain ⟨k₁, hk₁⟩ := hinf_set.nonempty
    let t₁ := s k₁
    have ht₁_Icc : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_Icc.1.trans (hs_gt k₁).le, hs_le k₁⟩
    have hceq₁ : cell k₁ = S := congrArg Subtype.val hk₁
    have hseg_t₁_S : seg t₁ ∈ PolyhedronOfForms S := hceq₁ ▸ hcell_seg k₁
    have hseg_t₀_S : seg t₀ ∈ PolyhedronOfForms S := by
      let F_S : Set ℝ := {t : ℝ | seg t ∈ PolyhedronOfForms S}
      have hF_S_cl : IsClosed F_S := (PolyhedronOfForms.isClosed S).preimage hseg_cont
      change t₀ ∈ F_S; rw [← hF_S_cl.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt ((1 - t₀) / ε)
      obtain ⟨k, hk_fib, hk_gt⟩ := hinf_set.exists_gt K
      have hceq : cell k = S := congrArg Subtype.val hk_fib
      have hk_mem : seg (s k) ∈ PolyhedronOfForms S := hceq ▸ hcell_seg k
      refine ⟨s k, hk_mem, ?_⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hs_gt k))]
      have hden : (1 - t₀) / ε < (k : ℝ) + 1 := by
        have : (K : ℝ) < (k : ℝ) := by exact_mod_cast hk_gt
        linarith
      have hlt_eps : (1 - t₀) / ((k : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hε] at hden; linarith
      dsimp only [s]; linarith
    obtain ⟨h₁, hh₁_H, hh₁_eq⟩ := hlin S hS
    have hτ_t₀ : τ (seg t₀) = h₁.evalReal (seg t₀) := hh₁_eq (seg t₀) hseg_t₀_S
    have hτ_t₁ : τ (seg t₁) = h₁.evalReal (seg t₁) := hh₁_eq (seg t₁) hseg_t₁_S
    by_cases hh₁_x : τ x ≤ h₁.evalReal x
    · exact absurd (le_csSup hT_bdd
        ⟨ht₁_Icc, Set.mem_biUnion (Finset.mem_filter.mpr ⟨hh₁_H, hh₁_x⟩) hτ_t₁.symm.le⟩)
        (not_le.mpr (hs_gt k₁))
    · push Not at hh₁_x
      have hd₀_pos : 0 < h₀.evalReal x - h₁.evalReal x := by linarith
      have h_t₀_le : h₀.evalReal (seg t₀) ≤ h₁.evalReal (seg t₀) := hτ_t₀ ▸ hh₀_le
      have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_Icc.1 fun h0 ↦ by
        rw [← h0, hseg0] at h_t₀_le; linarith
      have ht₁_pos : 0 < t₁ := ht₀_pos.trans (hs_gt k₁)
      have h_lin0 : (1 - t₀) * (h₀.evalReal x - h₁.evalReal x) +
          t₀ * (h₀.evalReal y - h₁.evalReal y) ≤ 0 := by
        have h0 := hseg_eval h₀ ht₀_Icc; have h1 := hseg_eval h₁ ht₀_Icc; linarith
      have h_prod_neg : t₀ * ((1 - t₁) * (h₀.evalReal x - h₁.evalReal x) +
          t₁ * (h₀.evalReal y - h₁.evalReal y)) < 0 := by
        have h_ident : t₀ * ((1 - t₁) * (h₀.evalReal x - h₁.evalReal x) +
              t₁ * (h₀.evalReal y - h₁.evalReal y)) =
            t₁ * ((1 - t₀) * (h₀.evalReal x - h₁.evalReal x) +
              t₀ * (h₀.evalReal y - h₁.evalReal y)) +
            (t₀ - t₁) * (h₀.evalReal x - h₁.evalReal x) := by ring
        rw [h_ident]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos ht₁_pos.le h_lin0,
          mul_neg_of_neg_of_pos (sub_neg.mpr (hs_gt k₁)) hd₀_pos]
      have h_lin1 := neg_of_mul_neg_right h_prod_neg ht₀_pos.le
      have h_lt_t₁ : h₀.evalReal (seg t₁) < τ (seg t₁) := by
        rw [hτ_t₁, hseg_eval h₀ ht₁_Icc, hseg_eval h₁ ht₁_Icc]; linarith
      exact absurd (le_csSup hT_bdd ⟨ht₁_Icc, Set.mem_biUnion hh₀_Hx h_lt_t₁.le⟩)
        (not_le.mpr (hs_gt k₁))
  have h1_T : (1 : ℝ) ∈ T := ht₀_eq_one ▸ ht₀_T
  obtain ⟨h, hh_Hx, hh_le⟩ := Set.mem_iUnion₂.mp h1_T.2
  rw [Set.mem_ofPred_eq, hseg1] at hh_le
  exact ⟨h, (Finset.mem_filter.mp hh_Hx).1, (Finset.mem_filter.mp hh_Hx).2, hh_le⟩

/-- **McNaughton's Representation Theorem (Surjectivity)**: the canonical evaluation homomorphism
`FreeMVAlgebra.toMcNaughtonFun n : FreeMVAlgebra (Fin n) → McNaughton.McNaughtonFun n` is
surjective for every `n : ℕ` (including `n = 0`). -/
theorem toMcNaughtonFun_surjective (n : ℕ) :
    Function.Surjective (toMcNaughtonFun n) := by
  classical
  intro g
  obtain ⟨τ, ⟨H, hτ⟩, hgeq⟩ := g.isMcNaughton'
  choose fSharp hfSharp using fun h : IntAffineForm n ↦ h.ofSharp_mem_range_toMcNaughtonFun
  let infFree (A : Finset (IntAffineForm n)) : FreeMVAlgebra (Fin n) :=
    listMvInf (A.toList.map fSharp)
  let 𝒜 : Finset (Finset (IntAffineForm n)) :=
    H.powerset.filter fun A ↦
      A.Nonempty ∧ ∀ y : Fin n → unitInterval, ∃ h ∈ A, McNaughtonFun.ofSharp h y ≤ g y
  let F : FreeMVAlgebra (Fin n) := listMvSup (𝒜.toList.map infFree)
  refine ⟨F, McNaughtonFun.ext fun x ↦ ?_⟩
  rw [toMcNaughtonFun_apply]
  have heval_infFree (A : Finset (IntAffineForm n)) (y : Fin n → unitInterval) :
      evalCube (infFree A) y = listMvInf (A.toList.map fun h ↦ McNaughtonFun.ofSharp h y) := by
    dsimp only [infFree]; rw [evalCube_def, eval_def, mvHom_listMvInf, List.map_map]
    congr 1; refine List.map_congr_left fun h _ ↦ ?_
    change evalCube (fSharp h) y = McNaughtonFun.ofSharp h y
    rw [← toMcNaughtonFun_apply, hfSharp h]
  have heval_F (y : Fin n → unitInterval) :
      evalCube F y = listMvSup (𝒜.toList.map fun A ↦ evalCube (infFree A) y) := by
    dsimp only [F]; rw [evalCube_def, eval_def, mvHom_listMvSup, List.map_map]; rfl
  refine le_antisymm (mvLe_icc_iff.mp ?_) (mvLe_icc_iff.mp ?_)
  · rw [heval_F x]
    refine listMvSup_mvLe fun u hu ↦ ?_
    rcases List.mem_map.mp hu with ⟨A, hA_list, rfl⟩
    obtain ⟨h, hhA, hle⟩ := (Finset.mem_filter.mp (Finset.mem_toList.mp hA_list)).2.2 x
    rw [heval_infFree A x]
    refine MVAlgebra.mvLe_trans (listMvInf_mvLe_of_mem ?_) (mvLe_icc_iff.mpr hle)
    exact List.mem_map.mpr ⟨h, Finset.mem_toList.mpr hhA, rfl⟩
  · let xr : Fin n → ℝ := fun i ↦ (x i : ℝ)
    have hxr_cube : xr ∈ unitCube n := fun i ↦ (x i).property
    let Ax : Finset (IntAffineForm n) := H.filter fun h ↦ τ xr ≤ h.evalReal xr
    have hAx_ne : Ax.Nonempty := by
      obtain ⟨h₀, hh₀_H, hτ_eq⟩ := hτ.2.2 xr hxr_cube
      exact ⟨h₀, Finset.mem_filter.mpr ⟨hh₀_H, hτ_eq.le⟩⟩
    have hAx_mem : Ax ∈ 𝒜 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hAx_ne, ?_⟩
      intro y
      let yr : Fin n → ℝ := fun i ↦ (y i : ℝ)
      have hyr_cube : yr ∈ unitCube n := fun i ↦ (y i).property
      obtain ⟨h, hh_H, hx_le, hy_le⟩ := exists_constituent_le_pair hτ hxr_cube hyr_cube
      refine ⟨h, Finset.mem_filter.mpr ⟨hh_H, hx_le⟩, Subtype.mk_le_mk.mpr ?_⟩
      change h.sharp yr ≤ (g.toFun y : ℝ)
      rw [IntAffineForm.sharp_apply, hgeq y]
      exact max_le (hτ.2.1 yr hyr_cube).1 ((min_le_right 1 _).trans hy_le)
    have hgx_le_inf : MVAlgebra.mvLe (g x) (evalCube (infFree Ax) x) := by
      rw [heval_infFree Ax x]
      refine mvLe_listMvInf fun u hu ↦ ?_
      rcases List.mem_map.mp hu with ⟨h, hh_list, rfl⟩
      have hx_le : τ xr ≤ h.evalReal xr := (Finset.mem_filter.mp (Finset.mem_toList.mp hh_list)).2
      rw [mvLe_icc_iff, Subtype.mk_le_mk, McNaughtonFun.coe_ofSharp_apply,
        IntAffineForm.sharp_apply]
      change (g.toFun x : ℝ) ≤ max 0 (min 1 (h.evalReal xr))
      rw [hgeq x]
      exact (le_min (hτ.2.1 xr hxr_cube).2 hx_le).trans (le_max_right 0 _)
    rw [heval_F x]
    exact MVAlgebra.mvLe_trans hgx_le_inf
      (mvLe_listMvSup_of_mem (List.mem_map.mpr ⟨Ax, Finset.mem_toList.mpr hAx_mem, rfl⟩))

/-- **McNaughton's Representation Theorem (Bijectivity)**: `FreeMVAlgebra.toMcNaughtonFun n` is
bijective for every `n : ℕ` (including `n = 0`). -/
theorem toMcNaughtonFun_bijective (n : ℕ) : Function.Bijective (toMcNaughtonFun n) :=
  ⟨toMcNaughtonFun_injective n, toMcNaughtonFun_surjective n⟩

/-- **McNaughton's Representation Theorem (Bundled MV-Isomorphism)**: for every `n : ℕ`
(including `n = 0`), `FreeMVAlgebra (Fin n)` is MV-isomorphic to `McNaughton.McNaughtonFun n`. -/
noncomputable def equivMcNaughtonFun (n : ℕ) :
    MVEquiv (FreeMVAlgebra (Fin n)) (McNaughton.McNaughtonFun n) :=
  MVEquiv.ofBijective (toMcNaughtonFun n) (toMcNaughtonFun_bijective n)

/-- Definitional unfolding of `FreeMVAlgebra.equivMcNaughtonFun`. -/
theorem equivMcNaughtonFun_def (n : ℕ) : ⇑(equivMcNaughtonFun n) = ⇑(toMcNaughtonFun n) := rfl

@[simp, grind =] theorem equivMcNaughtonFun_apply (n : ℕ) (f : FreeMVAlgebra (Fin n)) :
    equivMcNaughtonFun n f = toMcNaughtonFun n f := rfl

/-- Action of `FreeMVAlgebra.equivMcNaughtonFun n` on a free generator `var i`. -/
theorem equivMcNaughtonFun_var {n : ℕ} (i : Fin n) :
    equivMcNaughtonFun n (var i) = McNaughtonFun.proj i := rfl

/-- Underlying homomorphism of `FreeMVAlgebra.equivMcNaughtonFun n` is `toMcNaughtonFun n`. -/
theorem equivMcNaughtonFun_toMVHom (n : ℕ) :
    (equivMcNaughtonFun n).toMVHom = toMcNaughtonFun n := rfl

end McNaughtonRepresentation

end MVAlgebra.FreeMVAlgebra

/-! ### Section 3: Unit-Cube Homeomorphism, `ℤ`-Maps, `ℤ`-Retracts, and `ℤ`-Homeomorphisms -/

namespace McNaughton

section UnitCubeAndContinuous

/-- Every bundled McNaughton function `f : McNaughtonFun n` is continuous on `Fin n → unitInterval`.
-/
@[fun_prop]
theorem McNaughtonFun.continuous {n : ℕ} (f : McNaughtonFun n) : Continuous f := by
  obtain ⟨τ, ⟨_, hτ⟩, hfeq⟩ := f.isMcNaughton'
  let ι : (Fin n → unitInterval) → (Fin n → ℝ) := fun x i ↦ (x i : ℝ)
  have hcomp : Continuous (τ ∘ ι) := hτ.1.comp_continuous (by fun_prop) (fun x i ↦ (x i).property)
  have heq : (fun x ↦ ((f x : unitInterval) : ℝ)) = τ ∘ ι :=
    funext fun x ↦ by rw [← McNaughtonFun.toFun_eq_coe, hfeq x]; rfl
  exact Continuous.subtype_mk (heq ▸ hcomp) _

/-- Canonical bijection `(Fin n → unitInterval) ≃ unitCube n`. -/
def unitCubeEquiv {n : ℕ} : (Fin n → unitInterval) ≃ unitCube n where
  toFun x := ⟨fun i ↦ (x i : ℝ), fun i ↦ (x i).property⟩; invFun y i := ⟨y.val i, y.property i⟩
  left_inv _ := rfl; right_inv _ := Subtype.ext rfl

/-- Definitional unfolding of `McNaughton.unitCubeEquiv`. -/
theorem unitCubeEquiv_def {n : ℕ} (x : Fin n → unitInterval) :
    unitCubeEquiv x = ⟨fun i ↦ (x i : ℝ), fun i ↦ (x i).property⟩ := rfl

@[simp, grind =] theorem coe_unitCubeEquiv_apply {n : ℕ} (x : Fin n → unitInterval) :
    ((unitCubeEquiv x : unitCube n) : Fin n → ℝ) = fun i ↦ (x i : ℝ) := rfl

@[simp, grind =] theorem unitCubeEquiv_symm_apply {n : ℕ} (y : unitCube n) (i : Fin n) :
    unitCubeEquiv.symm y i = ⟨y.val i, y.property i⟩ := rfl

/-- Canonical homeomorphism `(Fin n → unitInterval) ≃ₜ unitCube n`. -/
def unitCubeHomeomorph {n : ℕ} : (Fin n → unitInterval) ≃ₜ unitCube n where
  toEquiv := unitCubeEquiv
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun i ↦ continuous_subtypeVal.comp (continuous_apply i)) _
  continuous_invFun := continuous_pi fun i ↦
    Continuous.subtype_mk ((continuous_apply i).comp continuous_subtypeVal) _

/-- Definitional unfolding of `McNaughton.unitCubeHomeomorph`. -/
theorem unitCubeHomeomorph_def {n : ℕ} :
    (unitCubeHomeomorph (n := n)).toEquiv = unitCubeEquiv := rfl

@[simp, grind =] theorem coe_unitCubeHomeomorph_apply {n : ℕ} (x : Fin n → unitInterval) :
    ((unitCubeHomeomorph x : unitCube n) : Fin n → ℝ) = fun i ↦ (x i : ℝ) := rfl

@[simp, grind =] theorem unitCubeHomeomorph_symm_apply {n : ℕ} (y : unitCube n) (i : Fin n) :
    unitCubeHomeomorph.symm y i = ⟨y.val i, y.property i⟩ := rfl

end UnitCubeAndContinuous

section ZMaps

/-- A `ℤ`-map `[0, 1]^m → [0, 1]^n`: an `n`-tuple of bundled McNaughton functions on
`[0, 1]^m`. -/
structure ZMap (m n : ℕ) where
  /-- Coordinate McNaughton functions `Fin n → McNaughtonFun m`. -/
  coords : Fin n → McNaughtonFun m

namespace ZMap
/-- Function coercion for `ℤ`-maps `[0, 1]^m → [0, 1]^n`. -/
instance instFunLike {m n : ℕ} :
    FunLike (ZMap m n) (Fin m → unitInterval) (Fin n → unitInterval) where
  coe z x j := z.coords j x
  coe_injective z₁ z₂ h := by
    cases z₁; cases z₂; congr 1; funext j
    exact McNaughtonFun.ext fun x ↦ congrFun (congrFun h x) j

/-- Extensionality for `ℤ`-maps by pointwise evaluation. -/
@[ext] theorem ext {m n : ℕ} {z₁ z₂ : ZMap m n} (h : ∀ x, z₁ x = z₂ x) : z₁ = z₂ :=
  DFunLike.ext z₁ z₂ h

/-- Extensionality for `ℤ`-maps by coordinate McNaughton functions. -/
theorem ext_coords {m n : ℕ} {z₁ z₂ : ZMap m n} (h : ∀ j, z₁.coords j = z₂.coords j) :
    z₁ = z₂ := ext fun x ↦ funext fun j ↦ congrArg (fun f : McNaughtonFun m ↦ f x) (h j)

@[simp] theorem coe_mk {m n : ℕ} (coords : Fin n → McNaughtonFun m) :
    ⇑(⟨coords⟩ : ZMap m n) = fun x j ↦ coords j x := rfl

@[simp, grind =] theorem coe_apply {m n : ℕ} (z : ZMap m n) (x : Fin m → unitInterval)
    (j : Fin n) : z x j = z.coords j x := rfl

/-- Every `ℤ`-map `z : ZMap m n` is continuous on `Fin m → unitInterval`. -/
@[fun_prop] theorem continuous {m n : ℕ} (z : ZMap m n) : Continuous z :=
  continuous_pi fun j ↦ (z.coords j).continuous

/-- Underlying continuous map of a `ℤ`-map `z : ZMap m n`. -/
def toContinuousMap {m n : ℕ} (z : ZMap m n) :
    C(Fin m → unitInterval, Fin n → unitInterval) := ⟨z, z.continuous⟩

/-- Definitional unfolding of `ZMap.toContinuousMap`. -/
theorem toContinuousMap_def {m n : ℕ} (z : ZMap m n) : ⇑z.toContinuousMap = ⇑z := rfl

@[simp, grind =] theorem toContinuousMap_apply {m n : ℕ} (z : ZMap m n)
    (x : Fin m → unitInterval) : z.toContinuousMap x = z x := rfl

/-- Identity `ℤ`-map on `[0, 1]^n`. -/
protected def id (n : ℕ) : ZMap n n := ⟨McNaughtonFun.proj⟩

/-- Definitional unfolding of `ZMap.id`. -/
theorem id_def (n : ℕ) : ZMap.id n = ⟨McNaughtonFun.proj⟩ := rfl

@[simp, grind =] theorem id_apply {n : ℕ} (x : Fin n → unitInterval) : ZMap.id n x = x := rfl

@[simp, grind =] theorem coords_id {n : ℕ} (j : Fin n) :
    (ZMap.id n).coords j = McNaughtonFun.proj j := rfl

/-- Contravariant pullback MV-homomorphism `McNaughtonFun n → McNaughtonFun m` induced by a
`ℤ`-map `z : ZMap m n`, acting by `f ↦ f ∘ z`. -/
noncomputable def pullbackMVHom {m n : ℕ} (z : ZMap m n) :
    MVHom (McNaughtonFun n) (McNaughtonFun m) :=
  (MVAlgebra.FreeMVAlgebra.lift z.coords).comp
    (MVAlgebra.FreeMVAlgebra.equivMcNaughtonFun n).symm.toMVHom

/-- Definitional unfolding of `ZMap.pullbackMVHom`. -/
theorem pullbackMVHom_def {m n : ℕ} (z : ZMap m n) :
    z.pullbackMVHom = (MVAlgebra.FreeMVAlgebra.lift z.coords).comp
      (MVAlgebra.FreeMVAlgebra.equivMcNaughtonFun n).symm.toMVHom := rfl

@[simp, grind =] theorem pullbackMVHom_apply {m n : ℕ} (z : ZMap m n) (f : McNaughtonFun n)
    (x : Fin m → unitInterval) : z.pullbackMVHom f x = f (z x) := by
  have h1 : (McNaughtonFun.evalMVHom x).comp (MVAlgebra.FreeMVAlgebra.lift z.coords) =
      MVAlgebra.FreeMVAlgebra.lift (z x) := by ext i; simp
  have h2 : (McNaughtonFun.evalMVHom (z x)).comp
      (MVAlgebra.FreeMVAlgebra.toMcNaughtonFun n) = MVAlgebra.FreeMVAlgebra.lift (z x) := by
    ext i; simp
  let u := (MVAlgebra.FreeMVAlgebra.equivMcNaughtonFun n).symm f
  have hu : MVAlgebra.FreeMVAlgebra.toMcNaughtonFun n u = f := by
    rw [← MVAlgebra.FreeMVAlgebra.equivMcNaughtonFun_apply]
    exact (MVAlgebra.FreeMVAlgebra.equivMcNaughtonFun n).apply_symm_apply f
  change (McNaughtonFun.evalMVHom x).comp (MVAlgebra.FreeMVAlgebra.lift z.coords) u = f (z x)
  rw [h1, ← h2]; change (MVAlgebra.FreeMVAlgebra.toMcNaughtonFun n u) (z x) = f (z x); rw [hu]

@[simp, grind =] theorem pullbackMVHom_proj {m n : ℕ} (z : ZMap m n) (j : Fin n) :
    z.pullbackMVHom (McNaughtonFun.proj j) = z.coords j := by ext x; simp

@[simp] theorem pullbackMVHom_id (n : ℕ) :
    (ZMap.id n).pullbackMVHom = MVHom.id (McNaughtonFun n) := by ext f x; simp

/-- Composition of `ℤ`-maps `z₂ : ZMap n p` and `z₁ : ZMap m n`. -/
noncomputable def comp {m n p : ℕ} (z₂ : ZMap n p) (z₁ : ZMap m n) : ZMap m p :=
  ⟨fun k ↦ z₁.pullbackMVHom (z₂.coords k)⟩

/-- Definitional unfolding of `ZMap.comp`. -/
theorem comp_def {m n p : ℕ} (z₂ : ZMap n p) (z₁ : ZMap m n) :
    z₂.comp z₁ = ⟨fun k ↦ z₁.pullbackMVHom (z₂.coords k)⟩ := rfl

@[simp, grind =] theorem comp_apply {m n p : ℕ} (z₂ : ZMap n p) (z₁ : ZMap m n)
    (x : Fin m → unitInterval) : z₂.comp z₁ x = z₂ (z₁ x) := by ext k; simp [comp_def]

@[simp, grind =] theorem coords_comp {m n p : ℕ} (z₂ : ZMap n p) (z₁ : ZMap m n) (k : Fin p) :
    (z₂.comp z₁).coords k = z₁.pullbackMVHom (z₂.coords k) := rfl

@[simp] theorem comp_id {m n : ℕ} (z : ZMap m n) : z.comp (ZMap.id m) = z := by ext x; simp

@[simp] theorem id_comp {m n : ℕ} (z : ZMap m n) : (ZMap.id n).comp z = z := by ext x; simp

/-- Associativity of composition of `ℤ`-maps. -/
theorem comp_assoc {m n p q : ℕ} (z₃ : ZMap p q) (z₂ : ZMap n p) (z₁ : ZMap m n) :
    (z₃.comp z₂).comp z₁ = z₃.comp (z₂.comp z₁) := by ext x; simp

/-- Contravariant functoriality of `ZMap.pullbackMVHom` under composition. -/
theorem pullbackMVHom_comp {m n p : ℕ} (z₂ : ZMap n p) (z₁ : ZMap m n) :
    (z₂.comp z₁).pullbackMVHom = z₁.pullbackMVHom.comp z₂.pullbackMVHom := by ext f x; simp
end ZMap

end ZMaps

section ZRetractsAndZHomeomorphs

/-- A subset `P ⊆ [0, 1]^n` is a *`ℤ`-retract* if there exists an idempotent `ℤ`-map
`η : ZMap n n` whose range equals `P`. -/
def IsZRetract {n : ℕ} (P : Set (Fin n → unitInterval)) : Prop :=
  ∃ η : ZMap n n, (∀ x, η (η x) = η x) ∧ Set.range η = P

/-- Definitional unfolding of `McNaughton.IsZRetract`. -/
theorem isZRetract_def {n : ℕ} (P : Set (Fin n → unitInterval)) :
    IsZRetract P = (∃ η : ZMap n n, (∀ x, η (η x) = η x) ∧ Set.range η = P) := rfl

@[simp, grind =] theorem isZRetract_iff {n : ℕ} (P : Set (Fin n → unitInterval)) :
    IsZRetract P ↔ ∃ η : ZMap n n, (∀ x, η (η x) = η x) ∧ Set.range η = P := Iff.rfl

private lemma mem_range_iff_eq_of_idem {n : ℕ} {η : ZMap n n}
    (hidem : ∀ x, η (η x) = η x) (x : Fin n → unitInterval) : x ∈ Set.range η ↔ η x = x :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸ hidem y, fun h ↦ ⟨x, h⟩⟩

/-- Every `ℤ`-retract of `[0, 1]^n` is nonempty. -/
theorem IsZRetract.nonempty {n : ℕ} {P : Set (Fin n → unitInterval)} (hP : IsZRetract P) :
    P.Nonempty := by obtain ⟨η, _, rfl⟩ := hP; exact ⟨η 0, 0, rfl⟩

/-- Every `ℤ`-retract of `[0, 1]^n` is closed. -/
theorem IsZRetract.isClosed {n : ℕ} {P : Set (Fin n → unitInterval)} (hP : IsZRetract P) :
    IsClosed P := by
  obtain ⟨η, hidem, rfl⟩ := hP
  have hset : Set.range η = {x : Fin n → unitInterval | η x = x} := by
    ext x; exact mem_range_iff_eq_of_idem hidem x
  rw [hset]; exact isClosed_eq η.continuous continuous_id

/-- Every `ℤ`-retract of `[0, 1]^n` is compact. -/
theorem IsZRetract.isCompact {n : ℕ} {P : Set (Fin n → unitInterval)} (hP : IsZRetract P) :
    IsCompact P := isCompact_univ.of_isClosed_subset hP.isClosed (Set.subset_univ _)

/-- Every `ℤ`-retract of `[0, 1]^n` is preconnected. -/
theorem IsZRetract.isPreconnected {n : ℕ} {P : Set (Fin n → unitInterval)}
    (hP : IsZRetract P) : IsPreconnected P := by
  obtain ⟨η, _, rfl⟩ := hP
  rw [← Set.image_univ]; exact isPreconnected_univ.image η η.continuous.continuousOn

/-- The full cube `Set.univ : Set (Fin n → unitInterval)` is a `ℤ`-retract. -/
theorem isZRetract_univ (n : ℕ) : IsZRetract (Set.univ : Set (Fin n → unitInterval)) :=
  ⟨ZMap.id n, fun _ ↦ rfl, by ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩⟩

/-- Positive witness: the half-interval `{x : Fin 1 → unitInterval | (x 0 : ℝ) ≤ 1 / 2}` is a
proper `ℤ`-retract of `[0, 1]¹`. -/
theorem isZRetract_half_unitInterval :
    IsZRetract {x : Fin 1 → unitInterval | (x 0 : ℝ) ≤ 1 / 2} := by
  let f : McNaughtonFun 1 := MVAlgebra.mvInf (McNaughtonFun.proj 0)
    (MVAlgebra.mvNeg (McNaughtonFun.proj 0))
  let η : ZMap 1 1 := ⟨fun _ ↦ f⟩
  have hf_apply (x : Fin 1 → unitInterval) :
      ((η x 0 : unitInterval) : ℝ) = min (x 0 : ℝ) (1 - (x 0 : ℝ)) := by
    change ((f x : unitInterval) : ℝ) = _; dsimp only [f]
    rw [McNaughtonFun.mvInf_apply, McNaughtonFun.mvNeg_apply, McNaughtonFun.proj_apply,
      coe_mvInf_icc, coe_mvNeg_icc]
  have hf_le_half (x : Fin 1 → unitInterval) : ((η x 0 : unitInterval) : ℝ) ≤ 1 / 2 := by
    rw [hf_apply]
    linarith [min_le_left (x 0 : ℝ) (1 - (x 0 : ℝ)), min_le_right (x 0 : ℝ) (1 - (x 0 : ℝ))]
  have hf_fix (x : Fin 1 → unitInterval) (hx : (x 0 : ℝ) ≤ 1 / 2) : η x = x := by
    ext i; rw [Fin.fin_one_eq_zero i, hf_apply, min_eq_left (by linarith : (x 0 : ℝ) ≤ 1 - _)]
  refine ⟨η, fun x ↦ hf_fix (η x) (hf_le_half x), ?_⟩
  ext x; exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ hf_le_half y, fun hx ↦ ⟨x, hf_fix x hx⟩⟩

/-- Negative witness: the empty set `∅` is not a `ℤ`-retract of `[0, 1]^n`. -/
theorem not_isZRetract_empty (n : ℕ) : ¬ IsZRetract (∅ : Set (Fin n → unitInterval)) :=
  fun h ↦ let ⟨_, hx⟩ := h.nonempty; hx

/-- Negative witness: the two-point boundary `{0, 1}` is not a `ℤ`-retract of `[0, 1]¹`. -/
theorem not_isZRetract_two_points :
    ¬ IsZRetract ({0, 1} : Set (Fin 1 → unitInterval)) := by
  intro hret; have hpre := hret.isPreconnected
  let U : Set (Fin 1 → unitInterval) := {x | (x 0 : ℝ) ≤ 1 / 3}
  let V : Set (Fin 1 → unitInterval) := {x | 2 / 3 ≤ (x 0 : ℝ)}
  have hU_cl : IsClosed U := isClosed_le (continuous_subtypeVal.comp (continuous_apply 0))
    continuous_const
  have hV_cl : IsClosed V := isClosed_le continuous_const
    (continuous_subtypeVal.comp (continuous_apply 0))
  have hsub : ({0, 1} : Set (Fin 1 → unitInterval)) ⊆ U ∪ V := by
    rintro x (rfl | rfl)
    · left; norm_num [U]
    · right; norm_num [V]
  have hdisj : Disjoint U V := Set.disjoint_iff.mpr fun x ⟨hxU, hxV⟩ ↦ by
    have h1 : (x 0 : ℝ) ≤ 1 / 3 := hxU; have h2 : 2 / 3 ≤ (x 0 : ℝ) := hxV; linarith
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed] at hpre
  · rcases hpre U V hU_cl hV_cl hsub hdisj with hsubU | hsubV
    · have h1U : (1 : Fin 1 → unitInterval) ∈ U := hsubU (Or.inr rfl); norm_num [U] at h1U
    · have h0V : (0 : Fin 1 → unitInterval) ∈ V := hsubV (Or.inl rfl); norm_num [V] at h0V
  · exact hret.isClosed

/-- A `ℤ`-homeomorphism between subsets `P ⊆ [0, 1]^m` and `Q ⊆ [0, 1]^n`: mutually inverse
`ℤ`-maps restricting to `P ↔ Q`. -/
structure ZHomeomorph {m n : ℕ} (P : Set (Fin m → unitInterval))
    (Q : Set (Fin n → unitInterval)) where
  /-- Forward `ℤ`-map restricting to `P → Q`. -/
  toZMap : ZMap m n
  /-- Inverse `ℤ`-map restricting to `Q → P`. -/
  invZMap : ZMap n m
  /-- Forward image condition `toZMap '' P ⊆ Q`. -/
  mapsTo : ∀ ⦃x : Fin m → unitInterval⦄, x ∈ P → toZMap x ∈ Q
  /-- Inverse image condition `invZMap '' Q ⊆ P`. -/
  invMapsTo : ∀ ⦃y : Fin n → unitInterval⦄, y ∈ Q → invZMap y ∈ P
  /-- Left inverse condition on `P`. -/
  left_inv : ∀ ⦃x : Fin m → unitInterval⦄, x ∈ P → invZMap (toZMap x) = x
  /-- Right inverse condition on `Q`. -/
  right_inv : ∀ ⦃y : Fin n → unitInterval⦄, y ∈ Q → toZMap (invZMap y) = y

namespace ZHomeomorph
/-- Extensionality for `ℤ`-homeomorphisms by their underlying forward and inverse `ℤ`-maps. -/
@[ext] theorem ext {m n : ℕ} {P : Set (Fin m → unitInterval)} {Q : Set (Fin n → unitInterval)}
    {e₁ e₂ : ZHomeomorph P Q} (hf : e₁.toZMap = e₂.toZMap) (hg : e₁.invZMap = e₂.invZMap) :
    e₁ = e₂ := by cases e₁; cases e₂; congr

/-- Identity `ℤ`-homeomorphism on `P ⊆ [0, 1]^n`. -/
@[refl] noncomputable def refl {n : ℕ} (P : Set (Fin n → unitInterval)) : ZHomeomorph P P where
  toZMap := ZMap.id n; invZMap := ZMap.id n
  mapsTo _ hx := hx; invMapsTo _ hy := hy; left_inv _ _ := rfl; right_inv _ _ := rfl

@[simp, grind =] theorem refl_toZMap {n : ℕ} (P : Set (Fin n → unitInterval)) :
    (refl P).toZMap = ZMap.id n := rfl

@[simp, grind =] theorem refl_invZMap {n : ℕ} (P : Set (Fin n → unitInterval)) :
    (refl P).invZMap = ZMap.id n := rfl

/-- Inverse `ℤ`-homeomorphism `Q → P` of `e : ZHomeomorph P Q`. -/
@[symm] def symm {m n : ℕ} {P : Set (Fin m → unitInterval)} {Q : Set (Fin n → unitInterval)}
    (e : ZHomeomorph P Q) : ZHomeomorph Q P where
  toZMap := e.invZMap; invZMap := e.toZMap
  mapsTo := e.invMapsTo; invMapsTo := e.mapsTo; left_inv := e.right_inv; right_inv := e.left_inv

@[simp, grind =] theorem symm_toZMap {m n : ℕ} {P : Set (Fin m → unitInterval)}
    {Q : Set (Fin n → unitInterval)} (e : ZHomeomorph P Q) : e.symm.toZMap = e.invZMap := rfl

@[simp, grind =] theorem symm_invZMap {m n : ℕ} {P : Set (Fin m → unitInterval)}
    {Q : Set (Fin n → unitInterval)} (e : ZHomeomorph P Q) : e.symm.invZMap = e.toZMap := rfl

@[simp] theorem symm_symm {m n : ℕ} {P : Set (Fin m → unitInterval)}
    {Q : Set (Fin n → unitInterval)} (e : ZHomeomorph P Q) : e.symm.symm = e := rfl

/-- Composition of `ℤ`-homeomorphisms `e₁ : ZHomeomorph P Q` and `e₂ : ZHomeomorph Q R`. -/
@[trans] noncomputable def trans {m n p : ℕ} {P : Set (Fin m → unitInterval)}
    {Q : Set (Fin n → unitInterval)} {R : Set (Fin p → unitInterval)}
    (e₁ : ZHomeomorph P Q) (e₂ : ZHomeomorph Q R) : ZHomeomorph P R where
  toZMap := e₂.toZMap.comp e₁.toZMap; invZMap := e₁.invZMap.comp e₂.invZMap
  mapsTo x hx := by rw [ZMap.comp_apply]; exact e₂.mapsTo (e₁.mapsTo hx)
  invMapsTo z hz := by rw [ZMap.comp_apply]; exact e₁.invMapsTo (e₂.invMapsTo hz)
  left_inv x hx := by
    rw [ZMap.comp_apply, ZMap.comp_apply, e₂.left_inv (e₁.mapsTo hx), e₁.left_inv hx]
  right_inv z hz := by
    rw [ZMap.comp_apply, ZMap.comp_apply, e₁.right_inv (e₂.invMapsTo hz), e₂.right_inv hz]

@[simp, grind =] theorem trans_toZMap {m n p : ℕ} {P : Set (Fin m → unitInterval)}
    {Q : Set (Fin n → unitInterval)} {R : Set (Fin p → unitInterval)}
    (e₁ : ZHomeomorph P Q) (e₂ : ZHomeomorph Q R) :
    (e₁.trans e₂).toZMap = e₂.toZMap.comp e₁.toZMap := rfl

@[simp, grind =] theorem trans_invZMap {m n p : ℕ} {P : Set (Fin m → unitInterval)}
    {Q : Set (Fin n → unitInterval)} {R : Set (Fin p → unitInterval)}
    (e₁ : ZHomeomorph P Q) (e₂ : ZHomeomorph Q R) :
    (e₁.trans e₂).invZMap = e₁.invZMap.comp e₂.invZMap := rfl

/-- Underlying topological homeomorphism `P ≃ₜ Q` induced by `e : ZHomeomorph P Q`. -/
def toHomeomorph {m n : ℕ} {P : Set (Fin m → unitInterval)} {Q : Set (Fin n → unitInterval)}
    (e : ZHomeomorph P Q) : P ≃ₜ Q where
  toFun x := ⟨e.toZMap x.val, e.mapsTo x.property⟩; invFun y :=
      ⟨e.invZMap y.val, e.invMapsTo y.property⟩
  left_inv x := Subtype.ext (e.left_inv x.property); right_inv y :=
      Subtype.ext (e.right_inv y.property)
  continuous_toFun := Continuous.subtype_mk (e.toZMap.continuous.comp continuous_subtypeVal) _
  continuous_invFun := Continuous.subtype_mk (e.invZMap.continuous.comp continuous_subtypeVal) _

@[simp, grind =] theorem coe_toHomeomorph_apply {m n : ℕ} {P : Set (Fin m → unitInterval)}
    {Q : Set (Fin n → unitInterval)} (e : ZHomeomorph P Q) (x : P) :
    ((e.toHomeomorph x : Q) : Fin n → unitInterval) = e.toZMap x.val := rfl

@[simp, grind =] theorem coe_toHomeomorph_symm_apply {m n : ℕ} {P : Set (Fin m → unitInterval)}
    {Q : Set (Fin n → unitInterval)} (e : ZHomeomorph P Q) (y : Q) :
    ((e.toHomeomorph.symm y : P) : Fin m → unitInterval) = e.invZMap y.val := rfl

end ZHomeomorph

/-- The `ℤ`-retract property is invariant under `ℤ`-homeomorphism. -/
theorem IsZRetract.of_zHomeomorph {m n : ℕ} {P : Set (Fin m → unitInterval)}
    {Q : Set (Fin n → unitInterval)} (hP : IsZRetract P) (e : ZHomeomorph P Q) :
    IsZRetract Q := by
  obtain ⟨η, hidem, rfl⟩ := hP
  refine ⟨(e.toZMap.comp η).comp e.invZMap, fun y ↦ ?_, ?_⟩
  · have hyP : η (e.invZMap y) ∈ Set.range η := ⟨e.invZMap y, rfl⟩
    have hθ_eq : ((e.toZMap.comp η).comp e.invZMap) y = e.toZMap (η (e.invZMap y)) := by simp
    rw [ZMap.comp_apply, ZMap.comp_apply, hθ_eq, e.left_inv hyP, hidem (e.invZMap y)]
  · ext y; simp only [Set.mem_range, ZMap.comp_apply]
    refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ e.mapsTo ⟨e.invZMap z, rfl⟩, fun hyQ ↦ ?_⟩
    have hfix := (mem_range_iff_eq_of_idem hidem _).mp (e.invMapsTo hyQ)
    exact ⟨y, by rw [hfix, e.right_inv hyQ]⟩

/-- Positive witness: reflection `x ↦ 1 - x` defines a `ℤ`-homeomorphism between the two
half-intervals `[0, 1/2]` and `[1/2, 1]` inside `[0, 1]¹`. -/
def zHomeomorphHalfUnitInterval :
    ZHomeomorph {x : Fin 1 → unitInterval | (x 0 : ℝ) ≤ 1 / 2}
      {x : Fin 1 → unitInterval | 1 / 2 ≤ (x 0 : ℝ)} where
  toZMap := ⟨fun _ ↦ MVAlgebra.mvNeg (McNaughtonFun.proj 0)⟩
  invZMap := ⟨fun _ ↦ MVAlgebra.mvNeg (McNaughtonFun.proj 0)⟩
  mapsTo x hx := by
    change (x 0 : ℝ) ≤ 1 / 2 at hx
    change 1 / 2 ≤ ((MVAlgebra.mvNeg (x 0) : unitInterval) : ℝ)
    rw [coe_mvNeg_icc]; linarith
  invMapsTo y hy := by
    change 1 / 2 ≤ (y 0 : ℝ) at hy
    change ((MVAlgebra.mvNeg (y 0) : unitInterval) : ℝ) ≤ 1 / 2
    rw [coe_mvNeg_icc]; linarith
  left_inv x _ := by ext i; rw [Fin.fin_one_eq_zero i]; simp
  right_inv y _ := by ext i; rw [Fin.fin_one_eq_zero i]; simp

/-- Positive witness: the upper half-interval `{x : Fin 1 → unitInterval | 1 / 2 ≤ (x 0 : ℝ)}`
is a proper `ℤ`-retract of `[0, 1]¹`, deduced via `IsZRetract.of_zHomeomorph`. -/
theorem isZRetract_upper_half_unitInterval :
    IsZRetract {x : Fin 1 → unitInterval | 1 / 2 ≤ (x 0 : ℝ)} :=
  isZRetract_half_unitInterval.of_zHomeomorph zHomeomorphHalfUnitInterval

end ZRetractsAndZHomeomorphs

end McNaughton

/-! ### Section 4: Projective MV-Algebras -/

namespace MVAlgebra
section Projective
universe u v w u₁

/-- An MV-algebra `A : Type u` is *projective* if every MV-homomorphism `f : MVHom A B` lifts
along every surjective MV-homomorphism `g : MVHom C B` (for `B, C : Type u`). -/
def IsProjectiveMV (A : Type u) [MVAlgebra A] : Prop :=
  ∀ {B C : Type u} [MVAlgebra B] [MVAlgebra C] (f : MVHom A B) (g : MVHom C B),
    Function.Surjective g → ∃ h : MVHom A C, g.comp h = f

/-- Definitional unfolding of `MVAlgebra.IsProjectiveMV`. -/
theorem isProjectiveMV_def (A : Type u) [MVAlgebra A] :
    IsProjectiveMV A =
      (∀ {B C : Type u} [MVAlgebra B] [MVAlgebra C] (f : MVHom A B) (g : MVHom C B),
        Function.Surjective g → ∃ h : MVHom A C, g.comp h = f) := rfl

@[simp, grind =] theorem isProjectiveMV_iff (A : Type u) [MVAlgebra A] :
    IsProjectiveMV A ↔
      ∀ {B C : Type u} [MVAlgebra B] [MVAlgebra C] (f : MVHom A B) (g : MVHom C B),
        Function.Surjective g → ∃ h : MVHom A C, g.comp h = f := Iff.rfl

/-- Universal lifting property across arbitrary universes for free MV-algebras. -/
theorem FreeMVAlgebra.lift_surjective {α : Type u} {B : Type v} {C : Type w}
    [MVAlgebra B] [MVAlgebra C] (f : MVHom (FreeMVAlgebra α) B) (g : MVHom C B)
    (hg : Function.Surjective g) :
    ∃ h : MVHom (FreeMVAlgebra α) C, g.comp h = f := by
  classical
  choose s hs using fun i : α ↦ hg (f (FreeMVAlgebra.var i))
  refine ⟨FreeMVAlgebra.lift s, FreeMVAlgebra.ext_hom fun i ↦ ?_⟩; simp [hs i]

/-- Every free MV-algebra `FreeMVAlgebra α` is projective. -/
theorem isProjectiveMV_free (α : Type u) : IsProjectiveMV (FreeMVAlgebra α) :=
  fun f g hg ↦ FreeMVAlgebra.lift_surjective f g hg

/-- Any projective MV-algebra `A : Type u` satisfies universal lifting across all universes
`B : Type v` and `C : Type w`. -/
theorem IsProjectiveMV.lift_univ {A : Type u} [MVAlgebra A] (hA : IsProjectiveMV A)
    {B : Type v} {C : Type w} [MVAlgebra B] [MVAlgebra C]
    (f : MVHom A B) (g : MVHom C B) (hg : Function.Surjective g) :
    ∃ h : MVHom A C, g.comp h = f := by
  let π : MVHom (FreeMVAlgebra A) A := FreeMVAlgebra.lift _root_.id
  obtain ⟨σ, hπσ⟩ := hA (MVHom.id A) π fun a ↦ ⟨FreeMVAlgebra.var a, rfl⟩
  obtain ⟨k, hgk⟩ := FreeMVAlgebra.lift_surjective (f.comp π) g hg
  exact ⟨k.comp σ, by rw [← MVHom.comp_assoc, hgk, MVHom.comp_assoc, hπσ, MVHom.comp_id]⟩

/-- Any retract of a free MV-algebra (across arbitrary universes) is projective. -/
theorem isProjectiveMV_of_retract_free {α : Type v} {A : Type u} [MVAlgebra A]
    (π : MVHom (FreeMVAlgebra α) A) (σ : MVHom A (FreeMVAlgebra α))
    (hπσ : π.comp σ = MVHom.id A) : IsProjectiveMV A := by
  intro B C _ _ f g hg
  obtain ⟨k, hgk⟩ := FreeMVAlgebra.lift_surjective (f.comp π) g hg
  exact ⟨k.comp σ, by rw [← MVHom.comp_assoc, hgk, MVHom.comp_assoc, hπσ, MVHom.comp_id]⟩

/-- Universal lifting across arbitrary universes for any retract of a free MV-algebra. -/
theorem lift_univ_of_retract_free {α : Type u₁} {A : Type u} {B : Type v} {C : Type w}
    [MVAlgebra A] [MVAlgebra B] [MVAlgebra C]
    (π : MVHom (FreeMVAlgebra α) A) (σ : MVHom A (FreeMVAlgebra α))
    (hπσ : π.comp σ = MVHom.id A) (f : MVHom A B) (g : MVHom C B)
    (hg : Function.Surjective g) : ∃ h : MVHom A C, g.comp h = f :=
  IsProjectiveMV.lift_univ (isProjectiveMV_of_retract_free π σ hπσ) f g hg

/-- Intrinsic characterization: `A` is projective if and only if the canonical surjection
`FreeMVAlgebra A → A` splits. -/
theorem isProjectiveMV_iff_retract_free_self (A : Type u) [MVAlgebra A] :
    IsProjectiveMV A ↔ ∃ (π : MVHom (FreeMVAlgebra A) A) (σ : MVHom A (FreeMVAlgebra A)),
      π.comp σ = MVHom.id A := by
  refine ⟨fun hA ↦ ?_, fun ⟨π, σ, hπσ⟩ ↦ isProjectiveMV_of_retract_free π σ hπσ⟩
  let π : MVHom (FreeMVAlgebra A) A := FreeMVAlgebra.lift _root_.id
  obtain ⟨σ, hπσ⟩ := hA (MVHom.id A) π fun a ↦ ⟨FreeMVAlgebra.var a, rfl⟩
  exact ⟨π, σ, hπσ⟩

/-- Finitely generated characterization: if `A` admits a surjective MV-homomorphism from
`FreeMVAlgebra (Fin n)`, then `A` is projective if and only if `A` is a retract of
`FreeMVAlgebra (Fin n)`. -/
theorem isProjectiveMV_iff_exists_retract_free {n : ℕ} {A : Type u} [MVAlgebra A]
    (hfg : ∃ π : MVHom (FreeMVAlgebra (Fin n)) A, Function.Surjective π) :
    IsProjectiveMV A ↔
      ∃ (π : MVHom (FreeMVAlgebra (Fin n)) A) (σ : MVHom A (FreeMVAlgebra (Fin n))),
        π.comp σ = MVHom.id A := by
  refine ⟨fun hA ↦ ?_, fun ⟨π, σ, hπσ⟩ ↦ isProjectiveMV_of_retract_free π σ hπσ⟩
  obtain ⟨π, hπ⟩ := hfg; obtain ⟨σ, hπσ⟩ := hA.lift_univ (MVHom.id A) π hπ; exact ⟨π, σ, hπσ⟩

/-- Projectivity of MV-algebras is preserved by arbitrary-universe `MVEquiv` isomorphisms. -/
theorem IsProjectiveMV.of_mvEquiv {A : Type u} {B : Type v} [MVAlgebra A] [MVAlgebra B]
    (hA : IsProjectiveMV A) (e : MVEquiv A B) : IsProjectiveMV B := by
  intro C₁ C₂ _ _ f g hg
  obtain ⟨k, hgk⟩ := hA.lift_univ (f.comp e.toMVHom) g hg
  refine ⟨k.comp e.symm.toMVHom, ?_⟩
  rw [← MVHom.comp_assoc, hgk, MVHom.comp_assoc]; ext x; simp

/-- Projectivity of MV-algebras is invariant under `MVEquiv`. -/
theorem isProjectiveMV_congr {A : Type u} {B : Type v} [MVAlgebra A] [MVAlgebra B]
    (e : MVEquiv A B) : IsProjectiveMV A ↔ IsProjectiveMV B :=
  ⟨fun hA ↦ hA.of_mvEquiv e, fun hB ↦ hB.of_mvEquiv e.symm⟩

end Projective

section Witnesses

universe u

/-- Canonical one-element `MVAlgebra` structure on `PUnit`. -/
instance instMVAlgebraPUnit : MVAlgebra PUnit :=
  ⟨fun _ _ ↦ .unit, fun _ ↦ .unit, .unit, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl,
   fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Positive witness: `FreeMVAlgebra (Fin 2)` is a projective MV-algebra. -/
theorem isProjectiveMV_free_fin_two : IsProjectiveMV (FreeMVAlgebra (Fin 2)) :=
  isProjectiveMV_free (Fin 2)

/-- Positive witness: the two-element Boolean MV-algebra `Bool` is projective. -/
theorem isProjectiveMV_bool : @IsProjectiveMV Bool (ofBooleanAlgebra Bool) := by
  let _ : MVAlgebra Bool := ofBooleanAlgebra Bool
  intro B C _ _ f g _
  let h : MVHom Bool C :=
    { toFun := fun b ↦ if b then mvOne else mvZero
      map_mvZero' := rfl
      map_mvNeg' := fun b ↦ by cases b <;> [rfl; exact mvNeg_one.symm]
      map_mvAdd' := fun a b ↦ by cases a <;> cases b <;> simp [ofBooleanAlgebra_mvAdd] }
  refine ⟨h, MVHom.ext fun b ↦ ?_⟩
  cases b
  · change g mvZero = f mvZero; rw [g.map_mvZero, f.map_mvZero]
  · change g mvOne = f mvOne; rw [g.map_mvOne, f.map_mvOne]

/-- Negative witness: the trivial one-element MV-algebra `PUnit` is not projective. -/
theorem not_isProjectiveMV_punit : ¬ IsProjectiveMV PUnit.{u + 1} := by
  let _ : MVAlgebra Bool := ofBooleanAlgebra Bool
  intro hP
  let g : MVHom (ULift.{u} Bool) PUnit.{u + 1} :=
    ⟨fun _ ↦ PUnit.unit, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  obtain ⟨h, _⟩ := hP (MVHom.id PUnit.{u + 1}) g fun _ ↦ ⟨ULift.up false, rfl⟩
  have h01 : (mvZero : ULift.{u} Bool) = mvOne :=
    h.map_mvZero.symm.trans ((congrArg h rfl).trans h.map_mvOne)
  exact Bool.false_ne_true (congrArg ULift.down h01)

/-- Negative witness: the 3-element Łukasiewicz chain `Set.Icc (0 : ℤ) 2` (`Ł₃`) is not
projective in the category of MV-algebras. -/
theorem not_isProjectiveMV_icc_two_int : ¬ IsProjectiveMV (Set.Icc (0 : ℤ) 2) := by
  let _ : MVAlgebra Bool := ofBooleanAlgebra Bool
  intro hL3
  let mid : Set.Icc (0 : ℤ) 2 := ⟨1, by decide, by decide⟩
  let π : MVHom (FreeMVAlgebra (Fin 1)) (Set.Icc (0 : ℤ) 2) := FreeMVAlgebra.lift fun _ ↦ mid
  have hπ : Function.Surjective π := by
    rintro ⟨y, hy0, hy2⟩
    rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl
    · exact ⟨mvZero, Subtype.ext rfl⟩
    · exact ⟨FreeMVAlgebra.var 0, Subtype.ext rfl⟩
    · exact ⟨mvOne, Subtype.ext rfl⟩
  obtain ⟨σ, _⟩ := hL3 (MVHom.id (Set.Icc (0 : ℤ) 2)) π hπ
  let evBool : MVHom (FreeMVAlgebra (Fin 1)) Bool := FreeMVAlgebra.lift fun _ ↦ false
  have hneg_mid : mvNeg mid = mid := Subtype.ext (by decide)
  have hb_eq : mvNeg (evBool (σ mid)) = evBool (σ mid) := by
    rw [← evBool.map_mvNeg, ← σ.map_mvNeg, hneg_mid]
  cases hb : evBool (σ mid) <;> rw [hb] at hb_eq <;> exact Bool.noConfusion hb_eq

end Witnesses

end MVAlgebra
