module

public import PaperLib.Computability.ComputableAnalysis.CauchyReal

import Mathlib.Data.List.GetD
import TauCeti.Computability.RE

/-!
# Banach--Mazur Computability, Finite Indexed Products, and Effective Limits

This module develops finite indexed product representations, Banach--Mazur sequential computability
between represented spaces, uniform effective convergence of single and double real sequences under
the Cauchy representation `cauchyRepReal`, and the semi-decidability of strict rational order cuts:

- **Finite indexed product representations**: `Weihrauch.Representation.piFin` on
  `∀ i : Fin n, X i`, `Weihrauch.Representation.piEquivFin` along any bijection `e : ι ≃ Fin n`,
  and `Weihrauch.Representation.piFintype` on `∀ i : ι, X i` for arbitrary `[Fintype ι]` (requiring
  zero `[Encodable ι]` or `[DecidableEq ι]` structure), with reindexing computable equivalence and
  coordinate/point/map/sequence characterizations.
- **Banach--Mazur computability**: `Computability.IsBanachMazurComputable` for partial and total
  maps, implication from Borel--Turing computability, closure under identity, computable constants,
  and composition, computable-point preservation, representation-equivalence invariance,
  coordinatewise characterization into `Representation.piFintype`, equivalence with restriction to
  `{x : X // δX.IsComputablePoint x}`, and a continuous non-Banach--Mazur witness on `ℝ`.
- **Effective limits and semi-decidable rational cuts on `ℝ`**: effective convergence of single and
  double computable sequences (`isComputablePoint_cauchyRepReal_of_effective_limit`,
  `isComputableMap_nat_prod_cauchyRepReal_iff`,
  `isComputableMap_nat_cauchyRepReal_of_double_limit`,
  `isComputableMap_nat_cauchyRepReal_of_abs_sub_le`), and recursive enumerability (plus
  non-decidability sharpness) of strict rational cuts
  (`rePred_lt_rat_of_isComputableMap_nat_cauchyRepReal`,
  `rePred_rat_lt_of_isComputableMap_nat_cauchyRepReal`,
  `exists_computable_seq_not_computablePred_pos`).

## Main declarations

- `Weihrauch.Representation.piFin`, `Weihrauch.Representation.piEquivFin`,
  `Weihrauch.Representation.piFintype`, `Weihrauch.Representation.computablyEquiv_piEquivFin`,
  `Computability.isComputableMap_eval_piFintype`,
  `Computability.isComputableMap_piFintype_lift_iff`,
  `Computability.isComputableMap_natRep_piFintype_iff`,
  `Computability.isComputablePoint_piFintype_iff`.
- `Computability.IsBanachMazurComputable`, `Computability.IsComputableMap.isBanachMazurComputable`,
  `Computability.IsBanachMazurComputable.comp`,
  `Computability.IsBanachMazurComputable.isComputablePoint_of_mem`,
  `Weihrauch.Representation.ComputablyEquiv.isBanachMazurComputable_congr`,
  `Computability.isBanachMazurComputable_piFintype_iff`,
  `Computability.isBanachMazurComputable_iff_restrict_isComputablePoint`,
  `Computability.exists_isContinuousMap_and_not_isBanachMazurComputable_cauchyRepReal`.
- `Computability.isComputablePoint_cauchyRepReal_of_effective_limit`,
  `Computability.isComputableMap_nat_prod_cauchyRepReal_iff`,
  `Computability.isComputableMap_nat_cauchyRepReal_of_double_limit`,
  `Computability.isComputableMap_nat_cauchyRepReal_of_abs_sub_le`,
  `Computability.rePred_lt_rat_of_isComputableMap_nat_cauchyRepReal`,
  `Computability.rePred_rat_lt_of_isComputableMap_nat_cauchyRepReal`,
  `Computability.exists_computable_seq_not_computablePred_pos`.

## References

* Holger Boche, Rafael F. Schaefer, H. Vincent Poor, *Algorithmic Computability and
  Approximability of Capacity-Achieving Input Distributions*, arXiv:2202.12617 (2022) (source
  licensed under CC BY 4.0).
-/

public section

/-! ### Finite indexed product representations -/

namespace Weihrauch.Representation

/-- Standard finite product representation `piFin δ` of `∀ i : Fin n, X i`, decoding coordinate `i`
via `δ i` along `unpairSeq w i.1`. -/
def piFin {n : ℕ} {X : Fin n → Type*} (δ : ∀ i : Fin n, Representation (X i)) :
    Representation (∀ i : Fin n, X i) where
  toPFun w := ⟨∀ i : Fin n, unpairSeq w i.val ∈ (δ i).dom,
    fun h i ↦ (δ i).eval (unpairSeq w i.val) (h i)⟩
  surjective x := by
    choose f hf using fun i : Fin n ↦ (δ i).exists_isName (x i)
    let g : ℕ → ℕ → ℕ := fun k ↦ if hk : k < n then f ⟨k, hk⟩ else fun _ ↦ 0
    have hname : ∀ i : Fin n, (δ i).IsName (unpairSeq (pairSeq g) i.val) (x i) := fun i ↦ by
      simpa [g, i.isLt] using hf i
    exact ⟨pairSeq g, fun i ↦ (hname i).mem_dom, funext fun i ↦ (hname i).eval_eq _⟩

/-- Definitional equality for `(piFin δ).toPFun`. -/
theorem piFin_def {n : ℕ} {X : Fin n → Type*} (δ : ∀ i : Fin n, Representation (X i)) (w : ℕ → ℕ) :
    (piFin δ) w = ⟨∀ i : Fin n, unpairSeq w i.val ∈ (δ i).dom,
      fun h i ↦ (δ i).eval (unpairSeq w i.val) (h i)⟩ := by rfl

/-- Domain of the standard finite product representation `piFin δ`. -/
@[simp, grind =]
theorem piFin_dom {n : ℕ} {X : Fin n → Type*} (δ : ∀ i : Fin n, Representation (X i)) :
    (piFin δ).dom = {w | ∀ i : Fin n, unpairSeq w i.val ∈ (δ i).dom} :=
  Set.ext fun w ↦ by change ((piFin δ) w).Dom ↔ _; rw [piFin_def]; rfl

/-- Naming characterization for `piFin δ`. -/
@[simp, grind =]
theorem isName_piFin_iff {n : ℕ} {X : Fin n → Type*} (δ : ∀ i : Fin n, Representation (X i))
    {w : ℕ → ℕ} {x : ∀ i : Fin n, X i} :
    (piFin δ).IsName w x ↔ ∀ i : Fin n, (δ i).IsName (unpairSeq w i.val) (x i) :=
  ⟨fun ⟨hw, hx⟩ i ↦ hx ▸ (δ i).isName_eval (hw i),
    fun h ↦ ⟨fun i ↦ (h i).mem_dom, funext fun i ↦ (h i).eval_eq _⟩⟩

/-- Membership characterization for `(piFin δ) w`. -/
@[simp, grind =]
theorem mem_piFin_iff {n : ℕ} {X : Fin n → Type*} {δ : ∀ i : Fin n, Representation (X i)}
    {w : ℕ → ℕ} {x : ∀ i : Fin n, X i} :
    x ∈ piFin δ w ↔ ∀ i : Fin n, x i ∈ δ i (unpairSeq w i.val) :=
  isName_piFin_iff δ

/-- Finite indexed product representation `piEquivFin e δ` of `∀ i : ι, X i` along an explicit
bijection `e : ι ≃ Fin n`, decoding coordinate `i` via `δ i` along `unpairSeq w (e i).1`. -/
def piEquivFin {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) {X : ι → Type*}
    (δ : ∀ i : ι, Representation (X i)) : Representation (∀ i : ι, X i) where
  toPFun w := ⟨∀ i : ι, unpairSeq w (e i).val ∈ (δ i).dom,
    fun h i ↦ (δ i).eval (unpairSeq w (e i).val) (h i)⟩
  surjective x := by
    choose f hf using fun i : ι ↦ (δ i).exists_isName (x i)
    let g : ℕ → ℕ → ℕ := fun k ↦ if hk : k < n then f (e.symm ⟨k, hk⟩) else fun _ ↦ 0
    have hname : ∀ i : ι, (δ i).IsName (unpairSeq (pairSeq g) (e i).val) (x i) := fun i ↦ by
      simpa [g, (e i).isLt] using hf i
    exact ⟨pairSeq g, fun i ↦ (hname i).mem_dom, funext fun i ↦ (hname i).eval_eq _⟩

/-- Definitional equality for `(piEquivFin e δ).toPFun`. -/
theorem piEquivFin_def {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) {X : ι → Type*}
    (δ : ∀ i : ι, Representation (X i)) (w : ℕ → ℕ) :
    (piEquivFin e δ) w = ⟨∀ i : ι, unpairSeq w (e i).val ∈ (δ i).dom,
      fun h i ↦ (δ i).eval (unpairSeq w (e i).val) (h i)⟩ := by rfl

/-- Domain of `piEquivFin e δ`. -/
@[simp, grind =]
theorem piEquivFin_dom {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) {X : ι → Type*}
    (δ : ∀ i : ι, Representation (X i)) :
    (piEquivFin e δ).dom = {w | ∀ i : ι, unpairSeq w (e i).val ∈ (δ i).dom} :=
  Set.ext fun w ↦ by change ((piEquivFin e δ) w).Dom ↔ _; rw [piEquivFin_def]; rfl

/-- Naming characterization for `piEquivFin e δ`. -/
@[simp, grind =]
theorem isName_piEquivFin_iff {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) {X : ι → Type*}
    (δ : ∀ i : ι, Representation (X i)) {w : ℕ → ℕ} {x : ∀ i : ι, X i} :
    (piEquivFin e δ).IsName w x ↔ ∀ i : ι, (δ i).IsName (unpairSeq w (e i).val) (x i) :=
  ⟨fun ⟨hw, hx⟩ i ↦ hx ▸ (δ i).isName_eval (hw i),
    fun h ↦ ⟨fun i ↦ (h i).mem_dom, funext fun i ↦ (h i).eval_eq _⟩⟩

/-- Membership characterization for `(piEquivFin e δ) w`. -/
@[simp, grind =]
theorem mem_piEquivFin_iff {ι : Type*} {n : ℕ} {e : ι ≃ Fin n} {X : ι → Type*}
    {δ : ∀ i : ι, Representation (X i)} {w : ℕ → ℕ} {x : ∀ i : ι, X i} :
    x ∈ piEquivFin e δ w ↔ ∀ i : ι, x i ∈ δ i (unpairSeq w (e i).val) :=
  isName_piEquivFin_iff e δ

/-- Along `_root_.Equiv.refl (Fin n)`, `piEquivFin` coincides with `piFin`. -/
@[simp, grind =]
theorem piEquivFin_refl {n : ℕ} {X : Fin n → Type*} (δ : ∀ i : Fin n, Representation (X i)) :
    piEquivFin (_root_.Equiv.refl (Fin n)) δ = piFin δ := by rfl

/-- Finite indexed product representation `piFintype δ` of `∀ i : ι, X i` for any finite index type
`[Fintype ι]`, defined via `Fintype.equivFin ι` without requiring `[Encodable ι]` or
`[DecidableEq ι]`. -/
noncomputable def piFintype {ι : Type*} [Fintype ι] {X : ι → Type*}
    (δ : ∀ i : ι, Representation (X i)) : Representation (∀ i : ι, X i) :=
  piEquivFin (Fintype.equivFin ι) δ

/-- Definitional equality for `piFintype`. -/
theorem piFintype_def {ι : Type*} [Fintype ι] {X : ι → Type*}
    (δ : ∀ i : ι, Representation (X i)) :
    piFintype δ = piEquivFin (Fintype.equivFin ι) δ := by rfl

/-- Domain of the finite indexed product representation `piFintype δ`. -/
@[simp, grind =]
theorem piFintype_dom {ι : Type*} [Fintype ι] {X : ι → Type*}
    (δ : ∀ i : ι, Representation (X i)) :
    (piFintype δ).dom = {w | ∀ i : ι, unpairSeq w (Fintype.equivFin ι i).val ∈ (δ i).dom} := by
  rw [piFintype_def, piEquivFin_dom]

/-- Naming characterization for `piFintype δ`. -/
@[simp, grind =]
theorem isName_piFintype_iff {ι : Type*} [Fintype ι] {X : ι → Type*}
    (δ : ∀ i : ι, Representation (X i)) {w : ℕ → ℕ} {x : ∀ i : ι, X i} :
    (piFintype δ).IsName w x ↔
      ∀ i : ι, (δ i).IsName (unpairSeq w (Fintype.equivFin ι i).val) (x i) :=
  isName_piEquivFin_iff (Fintype.equivFin ι) δ

/-- Membership characterization for `(piFintype δ) w`. -/
@[simp, grind =]
theorem mem_piFintype_iff {ι : Type*} [Fintype ι] {X : ι → Type*}
    {δ : ∀ i : ι, Representation (X i)} {w : ℕ → ℕ} {x : ∀ i : ι, X i} :
    x ∈ piFintype δ w ↔ ∀ i : ι, x i ∈ δ i (unpairSeq w (Fintype.equivFin ι i).val) :=
  isName_piFintype_iff δ

end Weihrauch.Representation

namespace Computability

open Weihrauch

/-! ### Computability of finite indexed products -/

section FiniteProducts

/-- Any finite lookup table `f : ℕ → ℕ` supported on `{0, …, n - 1}` is total computable. -/
private lemma computable_of_forall_ge_eq_zero :
    ∀ (n : ℕ) {f : ℕ → ℕ}, (∀ k, n ≤ k → f k = 0) → Computable f
  | 0, f, hf => (Computable.const 0).of_eq fun k ↦ (hf k (Nat.zero_le k)).symm
  | n + 1, f, hf => by
    let f' : ℕ → ℕ := fun k ↦ if k = n then 0 else f k
    have hf' : Computable f' := computable_of_forall_ge_eq_zero n fun k hk ↦ by
      rcases eq_or_lt_of_le hk with rfl | hlt
      · simp [f']
      · simp [f', ne_of_gt hlt, hf k (Nat.succ_le_of_lt hlt)]
    have hcond : Computable fun k : ℕ ↦ decide (k = n) :=
      (Primrec.eq.decide.comp Primrec.id (Primrec.const n)).to_comp
    refine (Computable.cond hcond (Computable.const (f n)) hf').of_eq fun k ↦ ?_
    by_cases hkn : k = n <;> simp [f', hkn]

private lemma isComputableMap_id_piEquivFin {ι : Type*} {n₁ n₂ : ℕ}
    (e₁ : ι ≃ Fin n₁) (e₂ : ι ≃ Fin n₂) {X : ι → Type*}
    (δ : ∀ i : ι, Representation (X i)) :
    IsComputableMap (Representation.piEquivFin e₁ δ) (Representation.piEquivFin e₂ δ)
      (PFun.id (∀ i : ι, X i)) := by
  let σ : ℕ → ℕ := fun k ↦ if hk : k < n₂ then (e₁ (e₂.symm ⟨k, hk⟩)).val else 0
  have hσ : Computable σ := computable_of_forall_ge_eq_zero n₂ fun k hk ↦ by
    simp [σ, not_lt.mpr hk]
  let idx : ℕ → ℕ := fun m ↦ Nat.pair (σ m.unpair.1) m.unpair.2
  have hidx : Computable idx :=
    Primrec₂.natPair.to_comp.comp
      (hσ.comp (Computable.fst.comp Computable.unpair))
      (Computable.snd.comp Computable.unpair)
  refine isComputableMap_iff.mpr ⟨fun p ↦ Part.some fun m ↦ p (idx m),
    isType2Computable_precomp hidx,
    isRealizer_lift_iff.mpr fun p x hx ↦ ⟨fun m ↦ p (idx m), Part.mem_some _, ?_⟩⟩
  rw [Representation.mem_piEquivFin_iff] at hx ⊢
  intro i
  have hσi : σ (e₂ i).val = (e₁ i).val := by simp [σ, (e₂ i).isLt]
  have hunp : unpairSeq (fun m ↦ p (idx m)) (e₂ i).val = unpairSeq p (e₁ i).val :=
    funext fun r ↦ by simp [idx, hσi]
  exact hunp ▸ hx i

/-- Reindexing `Representation.piEquivFin` along any two bijections `e₁ : ι ≃ Fin n₁` and
`e₂ : ι ≃ Fin n₂` yields computably equivalent representations, requiring no effective structure on
`ι`. -/
theorem _root_.Weihrauch.Representation.computablyEquiv_piEquivFin {ι : Type*} {n₁ n₂ : ℕ}
    (e₁ : ι ≃ Fin n₁) (e₂ : ι ≃ Fin n₂) {X : ι → Type*}
    (δ : ∀ i : ι, Representation (X i)) :
    (Representation.piEquivFin e₁ δ).ComputablyEquiv (Representation.piEquivFin e₂ δ) :=
  Representation.computablyEquiv_iff.mpr
    ⟨isComputableMap_id_piEquivFin e₁ e₂ δ, isComputableMap_id_piEquivFin e₂ e₁ δ⟩

/-- `Representation.piFintype δ` is computably equivalent to `Representation.piEquivFin e δ` for
every bijection `e : ι ≃ Fin n`. -/
theorem _root_.Weihrauch.Representation.computablyEquiv_piFintype_piEquivFin {ι : Type*}
    [Fintype ι] {n : ℕ} (e : ι ≃ Fin n) {X : ι → Type*}
    (δ : ∀ i : ι, Representation (X i)) :
    (Representation.piFintype δ).ComputablyEquiv (Representation.piEquivFin e δ) :=
  Representation.computablyEquiv_piEquivFin (Fintype.equivFin ι) e δ

/-- On `Fin n`, `Representation.piFintype δ` is computably equivalent to `Representation.piFin δ`.
-/
theorem _root_.Weihrauch.Representation.computablyEquiv_piFintype_piFin {n : ℕ}
    {X : Fin n → Type*} (δ : ∀ i : Fin n, Representation (X i)) :
    (Representation.piFintype δ).ComputablyEquiv (Representation.piFin δ) :=
  Representation.computablyEquiv_piFintype_piEquivFin (_root_.Equiv.refl (Fin n)) δ

/-- Coordinate evaluation at `i : ι` is `(piEquivFin e δ, δ i)`-computable. -/
theorem isComputableMap_eval_piEquivFin {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) {X : ι → Type*}
    (δ : ∀ j : ι, Representation (X j)) (i : ι) :
    IsComputableMap (Representation.piEquivFin e δ) (δ i)
      (((fun x : ∀ j : ι, X j ↦ x i) : (∀ j : ι, X j) → X i) : (∀ j : ι, X j) →. X i) := by
  refine isComputableMap_iff.mpr ⟨fun p ↦ Part.some (untupleStream p (e i).val),
    isType2Computable_untupleStream (e i).val,
    isRealizer_lift_iff.mpr fun p x hx ↦ ⟨untupleStream p (e i).val, Part.mem_some _, ?_⟩⟩
  have hunp : untupleStream p (e i).val = unpairSeq p (e i).val := funext fun _ ↦ by simp
  exact hunp ▸ (Representation.mem_piEquivFin_iff.mp hx) i

/-- Coordinate evaluation at `i : Fin n` is `(piFin δ, δ i)`-computable. -/
theorem isComputableMap_eval_piFin {n : ℕ} {X : Fin n → Type*}
    (δ : ∀ j : Fin n, Representation (X j)) (i : Fin n) :
    IsComputableMap (Representation.piFin δ) (δ i)
      (((fun x : ∀ j : Fin n, X j ↦ x i) : (∀ j : Fin n, X j) → X i) :
        (∀ j : Fin n, X j) →. X i) :=
  isComputableMap_eval_piEquivFin (_root_.Equiv.refl (Fin n)) δ i

/-- Coordinate evaluation at `i : ι` is `(piFintype δ, δ i)`-computable. -/
theorem isComputableMap_eval_piFintype {ι : Type*} [Fintype ι] {X : ι → Type*}
    (δ : ∀ j : ι, Representation (X j)) (i : ι) :
    IsComputableMap (Representation.piFintype δ) (δ i)
      (((fun x : ∀ j : ι, X j ↦ x i) : (∀ j : ι, X j) → X i) : (∀ j : ι, X j) →. X i) :=
  isComputableMap_eval_piEquivFin (Fintype.equivFin ι) δ i

private def piFinConsIdx (idx : ℕ) : ℕ :=
  match idx.unpair.1 with
  | 0 => 2 * idx.unpair.2
  | j + 1 => 2 * Nat.pair j idx.unpair.2 + 1

private lemma computable_piFinConsIdx : Computable piFinConsIdx := by
  have hfst : Computable fun idx : ℕ ↦ idx.unpair.1 := Computable.fst.comp Computable.unpair
  have hsnd : Computable fun idx : ℕ ↦ idx.unpair.2 := Computable.snd.comp Computable.unpair
  have hzero : Computable fun idx : ℕ ↦ 2 * idx.unpair.2 :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) hsnd
  have hsucc : Computable fun p : ℕ × ℕ ↦ 2 * Nat.pair p.2 p.1.unpair.2 + 1 :=
    Computable.succ.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Primrec₂.natPair.to_comp.comp Computable.snd (hsnd.comp Computable.fst)))
  refine (Computable.nat_casesOn hfst hzero hsucc.to₂).of_eq fun idx ↦ ?_
  dsimp only [piFinConsIdx]
  cases idx.unpair.1 <;> rfl

private lemma isComputableMap_finCons {n : ℕ} {X : Fin (n + 1) → Type*}
    (δ : ∀ i : Fin (n + 1), Representation (X i)) :
    IsComputableMap ((δ 0).prod (Representation.piFin (fun j : Fin n ↦ δ j.succ)))
      (Representation.piFin δ)
      (((fun p : X 0 × (∀ j : Fin n, X j.succ) ↦ Fin.cons p.1 p.2) :
        (X 0 × (∀ j : Fin n, X j.succ)) → ∀ i : Fin (n + 1), X i) :
        (X 0 × (∀ j : Fin n, X j.succ)) →. ∀ i : Fin (n + 1), X i) := by
  refine isComputableMap_iff.mpr ⟨fun w ↦ Part.some fun idx ↦ w (piFinConsIdx idx),
    isType2Computable_precomp computable_piFinConsIdx,
    isRealizer_lift_iff.mpr fun w p hp ↦
      ⟨fun idx ↦ w (piFinConsIdx idx), Part.mem_some _, ?_⟩⟩
  obtain ⟨hp0, hptail⟩ := Representation.mem_prod_iff.mp hp
  rw [Representation.mem_piFin_iff] at hptail ⊢
  intro i
  refine Fin.cases ?_ ?_ i
  · have hunp0 : unpairSeq (fun idx ↦ w (piFinConsIdx idx)) 0 = evenSubseq w :=
      funext fun _ ↦ by simp [piFinConsIdx]
    simpa [hunp0] using hp0
  · intro j
    have hunpj : unpairSeq (fun idx ↦ w (piFinConsIdx idx)) (j.val + 1) =
        unpairSeq (oddSubseq w) j.val := funext fun _ ↦ by simp [piFinConsIdx]
    rw [Fin.cons_succ, Fin.val_succ, hunpj]
    exact hptail j

/-- Lifting a finite family of `(δZ, δ i)`-computable total maps `f i : Z → X i` into
`Representation.piFin δ` is computable. -/
theorem IsComputableMap.piFinMk_total {n : ℕ} {X : Fin n → Type*} {Z : Type*}
    {δZ : Representation Z} {δ : ∀ i : Fin n, Representation (X i)}
    {f : ∀ i : Fin n, Z → X i}
    (hf : ∀ i : Fin n, IsComputableMap δZ (δ i) (f i : Z →. X i)) :
    IsComputableMap δZ (Representation.piFin δ)
      (((fun z : Z ↦ fun i : Fin n ↦ f i z) : Z → ∀ i : Fin n, X i) :
        Z →. ∀ i : Fin n, X i) := by
  induction n with
  | zero =>
    refine isComputableMap_iff.mpr ⟨fun _ ↦ Part.some fun _ ↦ 0,
      IsType2Computable.const (Computable.const 0),
      isRealizer_lift_iff.mpr fun _ _ _ ↦ ⟨fun _ ↦ 0, Part.mem_some _,
        Representation.mem_piFin_iff.mpr fun i ↦ i.elim0⟩⟩
  | succ n ih =>
    have hcomp := (isComputableMap_finCons δ).comp_total
      ((hf 0).prodMk_total (ih fun j ↦ hf j.succ))
    have heq : ((fun p : X 0 × (∀ j : Fin n, X j.succ) ↦ Fin.cons p.1 p.2) ∘
        fun z : Z ↦ (f 0 z, fun j : Fin n ↦ f j.succ z)) =
        fun z : Z ↦ fun i : Fin (n + 1) ↦ f i z :=
      funext fun _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    rwa [heq] at hcomp

/-- Universal property of `Representation.piFin` for computable total maps: `g : Z → ∀ i : Fin n,
X i` is `(δZ, piFin δ)`-computable iff each coordinate `z ↦ g z i` is `(δZ, δ i)`-computable. -/
theorem isComputableMap_piFin_lift_iff {n : ℕ} {X : Fin n → Type*} {Z : Type*}
    {δZ : Representation Z} {δ : ∀ i : Fin n, Representation (X i)}
    {g : Z → ∀ i : Fin n, X i} :
    IsComputableMap δZ (Representation.piFin δ) (g : Z →. ∀ i : Fin n, X i) ↔
      ∀ i : Fin n, IsComputableMap δZ (δ i) (((fun z : Z ↦ g z i) : Z → X i) : Z →. X i) :=
  ⟨fun hg i ↦ (isComputableMap_eval_piFin δ i).comp_total hg, IsComputableMap.piFinMk_total⟩

/-- Lifting a `[Fintype ι]`-indexed family of `(δZ, δ i)`-computable total maps `f i : Z → X i`
into `Representation.piFintype δ` is computable. -/
theorem IsComputableMap.piFintypeMk_total {ι : Type*} [Fintype ι] {X : ι → Type*} {Z : Type*}
    {δZ : Representation Z} {δ : ∀ i : ι, Representation (X i)}
    {f : ∀ i : ι, Z → X i}
    (hf : ∀ i : ι, IsComputableMap δZ (δ i) (f i : Z →. X i)) :
    IsComputableMap δZ (Representation.piFintype δ)
      (((fun z : Z ↦ fun i : ι ↦ f i z) : Z → ∀ i : ι, X i) : Z →. ∀ i : ι, X i) := by
  let e := Fintype.equivFin ι
  let δ' : ∀ j : Fin (Fintype.card ι), Representation (X (e.symm j)) := fun j ↦ δ (e.symm j)
  have hf' : ∀ j : Fin (Fintype.card ι),
      IsComputableMap δZ (δ' j) (((fun z : Z ↦ f (e.symm j) z) : Z → X (e.symm j)) :
        Z →. X (e.symm j)) :=
    fun j ↦ hf (e.symm j)
  obtain ⟨F, hF, hreal⟩ := isComputableMap_iff.mp (IsComputableMap.piFinMk_total hf')
  refine isComputableMap_iff.mpr ⟨F, hF, isRealizer_lift_iff.mpr fun p z hz ↦ ?_⟩
  obtain ⟨q, hqF, hqmem⟩ := isRealizer_lift_iff.mp hreal hz
  refine ⟨q, hqF, Representation.mem_piFintype_iff.mpr fun i ↦ ?_⟩
  have hmem : ∀ (i' : ι) (m : ℕ), e.symm (e i) = i' → (e i).val = m →
      f i' z ∈ δ i' (unpairSeq q m) := by
    rintro _ _ rfl rfl
    exact (Representation.mem_piFin_iff.mp hqmem) (e i)
  exact hmem i (e i).val (e.symm_apply_apply i) rfl

/-- Universal property of `Representation.piFintype` for computable total maps:
`g : Z → ∀ i : ι, X i` is `(δZ, piFintype δ)`-computable iff every coordinate `z ↦ g z i` is
`(δZ, δ i)`-computable. -/
@[grind =]
theorem isComputableMap_piFintype_lift_iff {ι : Type*} [Fintype ι] {X : ι → Type*} {Z : Type*}
    {δZ : Representation Z} {δ : ∀ i : ι, Representation (X i)}
    {g : Z → ∀ i : ι, X i} :
    IsComputableMap δZ (Representation.piFintype δ) (g : Z →. ∀ i : ι, X i) ↔
      ∀ i : ι, IsComputableMap δZ (δ i) (((fun z : Z ↦ g z i) : Z → X i) : Z →. X i) :=
  ⟨fun hg i ↦ (isComputableMap_eval_piFintype δ i).comp_total hg,
    IsComputableMap.piFintypeMk_total⟩

/-- Tuple-lifting form of `isComputableMap_piFintype_lift_iff`: `fun z i ↦ f i z` is
`(δZ, piFintype δ)`-computable iff `f i` is `(δZ, δ i)`-computable for every `i : ι`. -/
theorem isComputableMap_piFintype_tuple_iff {ι : Type*} [Fintype ι] {X : ι → Type*} {Z : Type*}
    {δZ : Representation Z} {δ : ∀ i : ι, Representation (X i)}
    {f : ∀ i : ι, Z → X i} :
    IsComputableMap δZ (Representation.piFintype δ)
      (((fun z : Z ↦ fun i : ι ↦ f i z) : Z → ∀ i : ι, X i) : Z →. ∀ i : ι, X i) ↔
      ∀ i : ι, IsComputableMap δZ (δ i) (f i : Z →. X i) :=
  isComputableMap_piFintype_lift_iff

/-- A sequence `seq : ℕ → ∀ i : ι, X i` into a finite product is
`(Representation.natRep, Representation.piFintype δ)`-computable iff every coordinate sequence
`fun k ↦ seq k i` is `(Representation.natRep, δ i)`-computable. -/
theorem isComputableMap_natRep_piFintype_iff {ι : Type*} [Fintype ι] {X : ι → Type*}
    {δ : ∀ i : ι, Representation (X i)} {seq : ℕ → ∀ i : ι, X i} :
    IsComputableMap Representation.natRep (Representation.piFintype δ)
      (seq : ℕ →. ∀ i : ι, X i) ↔
      ∀ i : ι, IsComputableMap Representation.natRep (δ i)
        (((fun k : ℕ ↦ seq k i) : ℕ → X i) : ℕ →. X i) :=
  isComputableMap_piFintype_lift_iff

/-- A tuple `x : ∀ i : Fin n, X i` is `(Representation.piFin δ)`-computable iff every coordinate
`x i` is `(δ i)`-computable. -/
theorem isComputablePoint_piFin_iff {n : ℕ} {X : Fin n → Type*}
    {δ : ∀ i : Fin n, Representation (X i)} {x : ∀ i : Fin n, X i} :
    (Representation.piFin δ).IsComputablePoint x ↔
      ∀ i : Fin n, (δ i).IsComputablePoint (x i) := by
  refine ⟨fun hx i ↦ (isComputableMap_eval_piFin δ i).isComputablePoint_apply hx, fun hx ↦ ?_⟩
  have hconst : IsComputableMap Representation.natRep (Representation.piFin δ)
      (((fun _ : ℕ ↦ x) : ℕ → ∀ i : Fin n, X i) : ℕ →. ∀ i : Fin n, X i) :=
    isComputableMap_piFin_lift_iff.mpr fun i ↦ IsComputableMap.const Representation.natRep (hx i)
  exact hconst.isComputablePoint_apply (Representation.isComputablePoint_natRep 0)

/-- A tuple `x : ∀ i : ι, X i` is `(Representation.piFintype δ)`-computable iff every coordinate
`x i` is `(δ i)`-computable. -/
@[grind =]
theorem isComputablePoint_piFintype_iff {ι : Type*} [Fintype ι] {X : ι → Type*}
    {δ : ∀ i : ι, Representation (X i)} {x : ∀ i : ι, X i} :
    (Representation.piFintype δ).IsComputablePoint x ↔
      ∀ i : ι, (δ i).IsComputablePoint (x i) := by
  refine ⟨fun hx i ↦ (isComputableMap_eval_piFintype δ i).isComputablePoint_apply hx, fun hx ↦ ?_⟩
  have hconst : IsComputableMap Representation.natRep (Representation.piFintype δ)
      (((fun _ : ℕ ↦ x) : ℕ → ∀ i : ι, X i) : ℕ →. ∀ i : ι, X i) :=
    isComputableMap_piFintype_lift_iff.mpr fun i ↦
      IsComputableMap.const Representation.natRep (hx i)
  exact hconst.isComputablePoint_apply (Representation.isComputablePoint_natRep 0)

end FiniteProducts

/-! ### Banach--Mazur computability on represented spaces -/

section BanachMazur

/-- A partial map $f : X \rightharpoonup Y$ between represented spaces is Banach--Mazur
$(\delta_X, \delta_Y)$-computable if every $(\nu_{\mathbb{N}}, \delta_X)$-computable sequence
`seq : ℕ → X` lying in $\mathrm{dom}(f)$ is mapped to a $(\nu_{\mathbb{N}}, \delta_Y)$-computable
sequence `out : ℕ → Y` with `∀ n, out n ∈ f (seq n)`. -/
def IsBanachMazurComputable {X Y : Type*} (δX : Representation X) (δY : Representation Y)
    (f : X →. Y) : Prop :=
  ∀ ⦃seq : ℕ → X⦄, IsComputableMap Representation.natRep δX (seq : ℕ →. X) →
    (∀ n : ℕ, (f (seq n)).Dom) →
    ∃ out : ℕ → Y, IsComputableMap Representation.natRep δY (out : ℕ →. Y) ∧
      ∀ n : ℕ, out n ∈ f (seq n)

/-- Definitional equality for `IsBanachMazurComputable`. -/
theorem isBanachMazurComputable_def {X Y : Type*} (δX : Representation X) (δY : Representation Y)
    (f : X →. Y) :
    IsBanachMazurComputable δX δY f =
      ∀ ⦃seq : ℕ → X⦄, IsComputableMap Representation.natRep δX (seq : ℕ →. X) →
        (∀ n : ℕ, (f (seq n)).Dom) →
        ∃ out : ℕ → Y, IsComputableMap Representation.natRep δY (out : ℕ →. Y) ∧
          ∀ n : ℕ, out n ∈ f (seq n) := by rfl

/-- Unfolding equivalence for `IsBanachMazurComputable`. -/
@[simp, grind =]
theorem isBanachMazurComputable_iff {X Y : Type*} {δX : Representation X}
    {δY : Representation Y} {f : X →. Y} :
    IsBanachMazurComputable δX δY f ↔
      ∀ ⦃seq : ℕ → X⦄, IsComputableMap Representation.natRep δX (seq : ℕ →. X) →
        (∀ n : ℕ, (f (seq n)).Dom) →
        ∃ out : ℕ → Y, IsComputableMap Representation.natRep δY (out : ℕ →. Y) ∧
          ∀ n : ℕ, out n ∈ f (seq n) := Iff.rfl

/-- Characterization of Banach--Mazur computability for the partial lift `(f : X →. Y)` of a total
map `f : X → Y`: every `(Representation.natRep, δX)`-computable sequence `seq : ℕ → X` is mapped to
the `(Representation.natRep, δY)`-computable sequence `fun n ↦ f (seq n)`. -/
@[grind =]
theorem isBanachMazurComputable_lift_iff {X Y : Type*} {δX : Representation X}
    {δY : Representation Y} {f : X → Y} :
    IsBanachMazurComputable δX δY (f : X →. Y) ↔
      ∀ ⦃seq : ℕ → X⦄, IsComputableMap Representation.natRep δX (seq : ℕ →. X) →
        IsComputableMap Representation.natRep δY (((fun n ↦ f (seq n)) : ℕ → Y) : ℕ →. Y) := by
  rw [isBanachMazurComputable_iff]
  refine ⟨fun hf seq hseq ↦ ?_, fun hf seq hseq _ ↦
    ⟨fun n ↦ f (seq n), hf hseq, fun n ↦ Part.mem_some (f (seq n))⟩⟩
  obtain ⟨out, hout, hmem⟩ := hf hseq (fun _ ↦ trivial)
  have heq : out = fun n ↦ f (seq n) := funext fun n ↦ Part.mem_some_iff.mp (hmem n)
  rwa [← heq]

/-- Every Borel--Turing `(δX, δY)`-computable partial map is Banach--Mazur `(δX, δY)`-computable.
-/
theorem IsComputableMap.isBanachMazurComputable {X Y : Type*} {δX : Representation X}
    {δY : Representation Y} {f : X →. Y} (hf : IsComputableMap δX δY f) :
    IsBanachMazurComputable δX δY f := by
  intro seq hseq hdom
  let out : ℕ → Y := fun n ↦ (f (seq n)).get (hdom n)
  have hcomp : f.comp (seq : ℕ →. X) = (out : ℕ →. Y) := PFun.ext fun n y ↦
    ⟨fun h ↦ by
      obtain ⟨x, hx, hy⟩ := Part.mem_bind_iff.mp h
      rw [PFun.coe_val, Part.mem_some_iff] at hx
      subst hx
      rw [PFun.coe_val, Part.mem_some_iff]
      exact Part.mem_unique hy (Part.get_mem (hdom n)),
     fun hy ↦ by
      rw [PFun.coe_val, Part.mem_some_iff] at hy
      exact Part.mem_bind_iff.mpr ⟨seq n, Part.mem_some _, hy ▸ Part.get_mem (hdom n)⟩⟩
  exact ⟨out, hcomp ▸ hf.comp hseq, fun n ↦ Part.get_mem (hdom n)⟩

/-- The partial identity map `PFun.id X` is Banach--Mazur `(δ, δ)`-computable. -/
theorem IsBanachMazurComputable.id {X : Type*} (δ : Representation X) :
    IsBanachMazurComputable δ δ (PFun.id X) :=
  (IsComputableMap.id δ).isBanachMazurComputable

/-- Any constant map taking a `δY`-computable value `c` is Banach--Mazur `(δX, δY)`-computable. -/
theorem IsBanachMazurComputable.const {X Y : Type*} (δX : Representation X)
    {δY : Representation Y} {c : Y} (hc : δY.IsComputablePoint c) :
    IsBanachMazurComputable δX δY (((fun _ : X ↦ c) : X → Y) : X →. Y) :=
  (IsComputableMap.const δX hc).isBanachMazurComputable

/-- Banach--Mazur computable partial maps are closed under composition `PFun.comp`. -/
theorem IsBanachMazurComputable.comp {X Y Z : Type*} {δX : Representation X}
    {δY : Representation Y} {δZ : Representation Z} {g : Y →. Z} {f : X →. Y}
    (hg : IsBanachMazurComputable δY δZ g) (hf : IsBanachMazurComputable δX δY f) :
    IsBanachMazurComputable δX δZ (g.comp f) := by
  intro seq hseq hdom
  have hdom_f : ∀ n : ℕ, (f (seq n)).Dom := fun n ↦ by
    obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp (hdom n)
    obtain ⟨y, hy, -⟩ := Part.mem_bind_iff.mp hz
    exact Part.dom_iff_mem.mpr ⟨y, hy⟩
  obtain ⟨mid, hmid_comp, hmid_mem⟩ := hf hseq hdom_f
  have hdom_g : ∀ n : ℕ, (g (mid n)).Dom := fun n ↦ by
    obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp (hdom n)
    obtain ⟨y, hy, hgz⟩ := Part.mem_bind_iff.mp hz
    rw [Part.mem_unique (hmid_mem n) hy]
    exact Part.dom_iff_mem.mpr ⟨z, hgz⟩
  obtain ⟨out, hout_comp, hout_mem⟩ := hg hmid_comp hdom_g
  exact ⟨out, hout_comp, fun n ↦ Part.mem_bind_iff.mpr ⟨mid n, hmid_mem n, hout_mem n⟩⟩

/-- Banach--Mazur computable total maps are closed under function composition. -/
theorem IsBanachMazurComputable.comp_total {X Y Z : Type*} {δX : Representation X}
    {δY : Representation Y} {δZ : Representation Z} {g : Y → Z} {f : X → Y}
    (hg : IsBanachMazurComputable δY δZ (g : Y →. Z))
    (hf : IsBanachMazurComputable δX δY (f : X →. Y)) :
    IsBanachMazurComputable δX δZ ((g ∘ f : X → Z) : X →. Z) := by
  rw [PFun.coe_comp g f]
  exact hg.comp hf

/-- Banach--Mazur computable partial maps preserve computable points. -/
theorem IsBanachMazurComputable.isComputablePoint_of_mem {X Y : Type*}
    {δX : Representation X} {δY : Representation Y} {f : X →. Y}
    (hf : IsBanachMazurComputable δX δY f) {x : X} {y : Y}
    (hx : δX.IsComputablePoint x) (hy : y ∈ f x) :
    δY.IsComputablePoint y := by
  have hconst : IsComputableMap Representation.natRep δX (((fun _ : ℕ ↦ x) : ℕ → X) : ℕ →. X) :=
    IsComputableMap.const Representation.natRep hx
  obtain ⟨out, hout, hmem⟩ := hf hconst (fun _ ↦ Part.dom_iff_mem.mpr ⟨y, hy⟩)
  have hout0 : out 0 = y := Part.mem_unique (hmem 0) hy
  exact hout0 ▸ hout.isComputablePoint_apply (Representation.isComputablePoint_natRep 0)

/-- Evaluating a Banach--Mazur computable total map at a computable point yields a computable
point. -/
theorem IsBanachMazurComputable.isComputablePoint_apply {X Y : Type*}
    {δX : Representation X} {δY : Representation Y} {f : X → Y}
    (hf : IsBanachMazurComputable δX δY (f : X →. Y)) {x : X}
    (hx : δX.IsComputablePoint x) :
    δY.IsComputablePoint (f x) :=
  hf.isComputablePoint_of_mem hx (Part.mem_some (f x))

/-- Banach--Mazur computability is invariant under replacing domain and codomain representations by
computably equivalent ones (`Weihrauch.Representation.ComputablyEquiv`). -/
theorem _root_.Weihrauch.Representation.ComputablyEquiv.isBanachMazurComputable_congr
    {X Y : Type*} {δX₁ δX₂ : Representation X} {δY₁ δY₂ : Representation Y}
    (hX : δX₁.ComputablyEquiv δX₂) (hY : δY₁.ComputablyEquiv δY₂) {f : X →. Y} :
    IsBanachMazurComputable δX₁ δY₁ f ↔ IsBanachMazurComputable δX₂ δY₂ f := by
  obtain ⟨hX₁₂, hX₂₁⟩ := Representation.computablyEquiv_iff.mp hX
  obtain ⟨hY₁₂, hY₂₁⟩ := Representation.computablyEquiv_iff.mp hY
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · have h := hY₁₂.isBanachMazurComputable.comp (hf.comp hX₂₁.isBanachMazurComputable)
    rwa [PFun.comp_id, PFun.id_comp] at h
  · have h := hY₂₁.isBanachMazurComputable.comp (hf.comp hX₁₂.isBanachMazurComputable)
    rwa [PFun.comp_id, PFun.id_comp] at h

/-- Coordinatewise characterization of Banach--Mazur computable partial maps into
`Representation.piFintype δ`. -/
theorem isBanachMazurComputable_piFintype_iff {ι : Type*} [Fintype ι] {X : ι → Type*} {Z : Type*}
    {δZ : Representation Z} {δ : ∀ i : ι, Representation (X i)}
    {g : Z →. ∀ i : ι, X i} :
    IsBanachMazurComputable δZ (Representation.piFintype δ) g ↔
      ∀ i : ι, IsBanachMazurComputable δZ (δ i)
        ((((fun x : ∀ j : ι, X j ↦ x i) : (∀ j : ι, X j) → X i) :
          (∀ j : ι, X j) →. X i).comp g) := by
  refine ⟨fun hg i ↦ (isComputableMap_eval_piFintype δ i).isBanachMazurComputable.comp hg,
    fun hcoord seq hseq hdom ↦ ?_⟩
  let out : ℕ → ∀ i : ι, X i := fun n ↦ (g (seq n)).get (hdom n)
  refine ⟨out, isComputableMap_natRep_piFintype_iff.mpr fun i ↦ ?_,
    fun n ↦ Part.get_mem (hdom n)⟩
  let proj_i : (∀ j : ι, X j) → X i := fun x ↦ x i
  have hdom_i : ∀ n : ℕ, (((proj_i : (∀ j : ι, X j) →. X i).comp g) (seq n)).Dom := fun n ↦
    Part.dom_iff_mem.mpr ⟨out n i,
      Part.mem_bind_iff.mpr ⟨out n, Part.get_mem (hdom n), Part.mem_some _⟩⟩
  obtain ⟨out_i, hout_i, hmem_i⟩ := hcoord i hseq hdom_i
  have heq : out_i = fun k ↦ out k i := funext fun n ↦ by
    obtain ⟨v, hv, hvi⟩ := Part.mem_bind_iff.mp (hmem_i n)
    rw [PFun.coe_val, Part.mem_some_iff] at hvi
    rw [hvi, Part.mem_unique hv (Part.get_mem (hdom n))]
  rwa [← heq]

/-- Coordinatewise characterization of Banach--Mazur computable total maps into
`Representation.piFintype δ`. -/
theorem isBanachMazurComputable_piFintype_lift_iff {ι : Type*} [Fintype ι] {X : ι → Type*}
    {Z : Type*} {δZ : Representation Z} {δ : ∀ i : ι, Representation (X i)}
    {g : Z → ∀ i : ι, X i} :
    IsBanachMazurComputable δZ (Representation.piFintype δ) (g : Z →. ∀ i : ι, X i) ↔
      ∀ i : ι, IsBanachMazurComputable δZ (δ i) (((fun z : Z ↦ g z i) : Z → X i) : Z →. X i) := by
  rw [isBanachMazurComputable_piFintype_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← PFun.coe_comp (fun x : ∀ j : ι, X j ↦ x i) g]
  rfl

/-- Tuple-lifting characterization of Banach--Mazur computable total maps into
`Representation.piFintype δ`. -/
theorem isBanachMazurComputable_piFintype_tuple_iff {ι : Type*} [Fintype ι] {X : ι → Type*}
    {Z : Type*} {δZ : Representation Z} {δ : ∀ i : ι, Representation (X i)}
    {f : ∀ i : ι, Z → X i} :
    IsBanachMazurComputable δZ (Representation.piFintype δ)
      (((fun z : Z ↦ fun i : ι ↦ f i z) : Z → ∀ i : ι, X i) : Z →. ∀ i : ι, X i) ↔
      ∀ i : ι, IsBanachMazurComputable δZ (δ i) (f i : Z →. X i) :=
  isBanachMazurComputable_piFintype_lift_iff

/-- A total map `g : Z → {x : X // P x}` into a subspace representation `δX.subtype P` is
`(δZ, δX.subtype P)`-computable iff `z ↦ (g z).1` is `(δZ, δX)`-computable. -/
theorem isComputableMap_subtype_lift_iff {X Z : Type*} {δZ : Representation Z}
    {δX : Representation X} {P : X → Prop} {g : Z → {x : X // P x}} :
    IsComputableMap δZ (δX.subtype P) (g : Z →. {x : X // P x}) ↔
      IsComputableMap δZ δX (((fun z : Z ↦ (g z).val) : Z → X) : Z →. X) := by
  refine ⟨fun hg ↦ (isComputableMap_subtypeVal δX P).comp_total hg, fun hg ↦ ?_⟩
  obtain ⟨F, hF, hreal⟩ := isComputableMap_iff.mp hg
  refine isComputableMap_iff.mpr ⟨F, hF, isRealizer_lift_iff.mpr fun p z hz ↦ ?_⟩
  obtain ⟨q, hqF, hqX⟩ := isRealizer_lift_iff.mp hreal hz
  exact ⟨q, hqF, (Representation.mem_subtype_iff).mpr hqX⟩

/-- A partial map `f : X →. Y` is Banach--Mazur `(δX, δY)`-computable if and only if its
restriction to the computable-point subspace `{x : X // δX.IsComputablePoint x}` is Banach--Mazur
`(δX.subtype δX.IsComputablePoint, δY)`-computable. -/
theorem isBanachMazurComputable_iff_restrict_isComputablePoint {X Y : Type*}
    {δX : Representation X} {δY : Representation Y} {f : X →. Y} :
    IsBanachMazurComputable δX δY f ↔
      IsBanachMazurComputable (δX.subtype δX.IsComputablePoint) δY
        (fun x : {x : X // δX.IsComputablePoint x} ↦ f x.val) := by
  have hcomp_val : (fun x : {x : X // δX.IsComputablePoint x} ↦ f x.val) =
      f.comp ((Subtype.val : {x : X // δX.IsComputablePoint x} → X) :
        {x : X // δX.IsComputablePoint x} →. X) := PFun.ext fun x y ↦
    ⟨fun hy ↦ Part.mem_bind_iff.mpr ⟨x.val, Part.mem_some x.val, hy⟩,
     fun h ↦ by
      obtain ⟨v, hv, hy⟩ := Part.mem_bind_iff.mp h
      rw [PFun.coe_val, Part.mem_some_iff] at hv
      exact hv ▸ hy⟩
  refine ⟨fun hf ↦ hcomp_val ▸
      hf.comp (isComputableMap_subtypeVal δX δX.IsComputablePoint).isBanachMazurComputable,
    fun hf_sub seq hseq hdom ↦ ?_⟩
  have hcp : ∀ n : ℕ, δX.IsComputablePoint (seq n) :=
    fun n ↦ hseq.isComputablePoint_apply (Representation.isComputablePoint_natRep n)
  let seqSub : ℕ → {x : X // δX.IsComputablePoint x} := fun n ↦ ⟨seq n, hcp n⟩
  have hseqSub : IsComputableMap Representation.natRep (δX.subtype δX.IsComputablePoint)
      (seqSub : ℕ →. {x : X // δX.IsComputablePoint x}) :=
    isComputableMap_subtype_lift_iff.mpr hseq
  exact hf_sub hseqSub hdom

/-- Total-map specialization of `isBanachMazurComputable_iff_restrict_isComputablePoint`:
`IsBanachMazurComputable δX δY (f : X →. Y)` holds iff the restriction
`x ↦ f x.1` on `{x : X // δX.IsComputablePoint x}` is Banach--Mazur computable. -/
theorem isBanachMazurComputable_lift_iff_restrict_isComputablePoint {X Y : Type*}
    {δX : Representation X} {δY : Representation Y} {f : X → Y} :
    IsBanachMazurComputable δX δY (f : X →. Y) ↔
      IsBanachMazurComputable (δX.subtype δX.IsComputablePoint) δY
        (((fun x : {x : X // δX.IsComputablePoint x} ↦ f x.val) :
          {x : X // δX.IsComputablePoint x} → Y) :
          {x : X // δX.IsComputablePoint x} →. Y) :=
  isBanachMazurComputable_iff_restrict_isComputablePoint

/-- Positive non-vacuity witness on `ℝ`: there exists a Banach--Mazur computable function under
`cauchyRepReal`. -/
theorem exists_isBanachMazurComputable_cauchyRepReal :
    ∃ f : ℝ → ℝ, IsBanachMazurComputable cauchyRepReal cauchyRepReal (f : ℝ →. ℝ) :=
  ⟨_root_.id, IsBanachMazurComputable.id cauchyRepReal⟩

/-- Separation witness on `ℝ`: there exists a continuous and `(cauchyRepReal,
cauchyRepReal)`-continuous function `f : ℝ → ℝ` that is not Banach--Mazur
`(cauchyRepReal, cauchyRepReal)`-computable. -/
theorem exists_isContinuousMap_and_not_isBanachMazurComputable_cauchyRepReal :
    ∃ f : ℝ → ℝ, Continuous f ∧
      IsContinuousMap cauchyRepReal cauchyRepReal (f : ℝ →. ℝ) ∧
      ¬ IsBanachMazurComputable cauchyRepReal cauchyRepReal (f : ℝ →. ℝ) := by
  obtain ⟨c, hc⟩ := exists_not_isComputablePoint_cauchyRepReal
  let f : ℝ → ℝ := fun _ ↦ c
  refine ⟨f, continuous_const, IsContinuousMap.const cauchyRepReal cauchyRepReal c,
    fun hbm ↦ hc ?_⟩
  exact hbm.isComputablePoint_apply (isComputablePoint_cauchyRepReal_rat 0)

end BanachMazur

/-! ### Effective convergence and semi-decidable rational cuts on `ℝ` -/

section EffectiveLimitsAndCuts

private lemma two_zpow_succ_half_add (m : ℕ) :
    (2 : ℝ) ^ (-((m : ℤ) + 1)) + (2 : ℝ) ^ (-((m : ℤ) + 1)) = (2 : ℝ) ^ (-(m : ℤ)) := by
  have h : -((m : ℤ) + 1) = -(m : ℤ) - 1 := by ring
  rw [h, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  ring

/-- **Effective single-sequence limit theorem**: if `seq : ℕ → ℝ` is
`(Representation.natRep, cauchyRepReal)`-computable and converges to `x : ℝ` with a computable
modulus `φ : ℕ → ℕ` satisfying `|x - seq n| ≤ 2^{-M}` whenever `n ≥ φ M`, then `x` is a
`cauchyRepReal`-computable real number. -/
theorem isComputablePoint_cauchyRepReal_of_effective_limit {seq : ℕ → ℝ} {x : ℝ} {φ : ℕ → ℕ}
    (hseq : IsComputableMap Representation.natRep cauchyRepReal (seq : ℕ →. ℝ))
    (hφ : Computable φ)
    (hlim : ∀ M n : ℕ, φ M ≤ n → |x - seq n| ≤ (2 : ℝ) ^ (-(M : ℤ))) :
    cauchyRepReal.IsComputablePoint x := by
  obtain ⟨μ, hμ, hbnd⟩ := isComputableMap_nat_cauchyRepReal_iff.mp hseq
  let m2 : ℕ → ℕ := fun m ↦ m + 2
  have hm2 : Computable m2 := Computable.succ.comp Computable.succ
  let qseq : ℕ → ℚ := fun m ↦ μ (φ (m2 m)) (m2 m)
  have hqseq : Computable qseq := hμ.comp (hφ.comp hm2) hm2
  let p : ℕ → ℕ := fun m ↦ @Encodable.encode ℚ Primcodable.toEncodable (qseq m)
  refine Representation.isComputablePoint_iff.mpr
    ⟨p, Computable.encode.comp hqseq, mem_cauchyRepReal_of_abs_sub_le fun m ↦ ?_⟩
  have hdec : Denumerable.ofNat ℚ (p m) = qseq m := Denumerable.ofNat_encode (qseq m)
  rw [hdec]
  have h1 : |x - seq (φ (m + 2))| ≤ (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℤ) + 1)) := by
    simpa [Nat.cast_add, add_assoc] using hlim (m + 2) (φ (m + 2)) le_rfl
  have h2 : |seq (φ (m + 2)) - (qseq m : ℝ)| ≤ (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℤ) + 1)) := by
    simpa [qseq, m2, Nat.cast_add, add_assoc] using hbnd (φ (m + 2)) (m + 2)
  have htri : |x - (qseq m : ℝ)| ≤ |x - seq (φ (m + 2))| + |seq (φ (m + 2)) - (qseq m : ℝ)| := by
    simpa using abs_add_le (x - seq (φ (m + 2))) (seq (φ (m + 2)) - (qseq m : ℝ))
  calc
    |x - (qseq m : ℝ)| ≤ (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℤ) + 1)) +
        (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℤ) + 1)) := htri.trans (add_le_add h1 h2)
    _ = (2 : ℝ) ^ (-((m : ℤ) + 1)) := by
      simpa [Nat.cast_add] using two_zpow_succ_half_add (m + 1)

/-- Strict-inequality variant of `isComputablePoint_cauchyRepReal_of_effective_limit`: if a
`(Representation.natRep, cauchyRepReal)`-computable sequence `seq : ℕ → ℝ` satisfies
`|x - seq n| < 2^{-M}` whenever `n ≥ φ M` for a computable modulus `φ : ℕ → ℕ`, then `x` is
`cauchyRepReal`-computable. -/
theorem isComputablePoint_cauchyRepReal_of_effective_limit_lt {seq : ℕ → ℝ} {x : ℝ} {φ : ℕ → ℕ}
    (hseq : IsComputableMap Representation.natRep cauchyRepReal (seq : ℕ →. ℝ))
    (hφ : Computable φ)
    (hlim : ∀ M n : ℕ, φ M ≤ n → |x - seq n| < (2 : ℝ) ^ (-(M : ℤ))) :
    cauchyRepReal.IsComputablePoint x :=
  isComputablePoint_cauchyRepReal_of_effective_limit hseq hφ fun M n hMn ↦ (hlim M n hMn).le

/-- Cantor pairing `(k, n) ↦ Nat.pair k n` is
`(Representation.natRep.prod Representation.natRep, Representation.natRep)`-computable. -/
theorem isComputableMap_natPair :
    IsComputableMap (Representation.natRep.prod Representation.natRep) Representation.natRep
      (((fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2) : ℕ × ℕ → ℕ) : ℕ × ℕ →. ℕ) := by
  let req : List ℕ → ℕ → ℕ := fun _ _ ↦ 2
  let out : List ℕ → ℕ → ℕ := fun u _ ↦ Nat.pair (u.getD 0 0) (u.getD 1 0)
  let F : (ℕ → ℕ) → ℕ → ℕ := fun w _ ↦ Nat.pair (w 0) (w 1)
  have hout : Computable₂ out :=
    (Primrec₂.natPair.comp
      ((Primrec.list_getD (0 : ℕ)).comp Primrec.fst (Primrec.const 0))
      ((Primrec.list_getD (0 : ℕ)).comp Primrec.fst (Primrec.const 1))).to_comp.to₂
  have hF : IsType2Computable (fun w : ℕ → ℕ ↦ Part.some (F w)) :=
    IsType2Computable.of_req_out (Computable.const 2).to₂ hout (fun _ _ _ _ _ ↦ rfl)
      (fun u v _ huv hle ↦ by
        have h0 : 0 < u.length := by omega
        have h1 : 1 < u.length := by omega
        have hv0 := huv.getElem h0
        have hv1 := huv.getElem h1
        have h0v : 0 < v.length := lt_of_lt_of_le h0 huv.length_le
        have h1v : 1 < v.length := lt_of_lt_of_le h1 huv.length_le
        simp [out, List.getD_eq_getElem?_getD, h0, h1, h0v, h1v, hv0, hv1])
      fun w _ ↦ ⟨2, le_rfl, by
        dsimp only [out, F]
        rw [getD_prefixWord w (by omega : 0 < 2) 0, getD_prefixWord w (by omega : 1 < 2) 0]⟩
  refine isComputableMap_iff.mpr ⟨fun w ↦ Part.some (F w), hF,
    isRealizer_lift_iff.mpr fun w kn hkn ↦ ⟨F w, Part.mem_some _, ?_⟩⟩
  obtain ⟨hk, hn⟩ := Representation.mem_prod_iff.mp hkn
  rw [Representation.mem_natRep_iff] at hk hn ⊢
  simp [F, hk, hn]

/-- Cantor unpairing `Nat.unpair : ℕ → ℕ × ℕ` is
`(Representation.natRep, Representation.natRep.prod Representation.natRep)`-computable. -/
theorem isComputableMap_natUnpair :
    IsComputableMap Representation.natRep (Representation.natRep.prod Representation.natRep)
      (Nat.unpair : ℕ →. ℕ × ℕ) := by
  have hfst : IsComputableMap Representation.natRep Representation.natRep
      (((fun s : ℕ ↦ s.unpair.1) : ℕ → ℕ) : ℕ →. ℕ) :=
    isComputableMap_natRep_iff.mpr
      ⟨fun s _ ↦ s.unpair.1, (Computable.fst.comp (Computable.unpair.comp Computable.fst)).to₂,
        fun _ ↦ by simp⟩
  have hsnd : IsComputableMap Representation.natRep Representation.natRep
      (((fun s : ℕ ↦ s.unpair.2) : ℕ → ℕ) : ℕ →. ℕ) :=
    isComputableMap_natRep_iff.mpr
      ⟨fun s _ ↦ s.unpair.2, (Computable.snd.comp (Computable.unpair.comp Computable.fst)).to₂,
        fun _ ↦ by simp⟩
  exact hfst.prodMk_total hsnd

/-- A double sequence `a : ℕ → ℕ → ℝ` is
`(Representation.natRep.prod Representation.natRep, cauchyRepReal)`-computable (via
`Function.uncurry a`) if and only if there exists a rational approximation family
`μ : ℕ → ℕ → ℕ → ℚ`, computable on `ℕ × ℕ × ℕ`, satisfying `|a k n - μ k n m| ≤ 2^{-m}` for all
`k, n, m : ℕ`. -/
theorem isComputableMap_nat_prod_cauchyRepReal_iff {a : ℕ → ℕ → ℝ} :
    IsComputableMap (Representation.natRep.prod Representation.natRep) cauchyRepReal
      ((Function.uncurry a : ℕ × ℕ → ℝ) : ℕ × ℕ →. ℝ) ↔
      ∃ μ : ℕ → ℕ → ℕ → ℚ,
        Computable (fun p : ℕ × ℕ × ℕ ↦ μ p.1 p.2.1 p.2.2) ∧
        ∀ k n m : ℕ, |a k n - (μ k n m : ℝ)| ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
  refine ⟨fun ha ↦ ?_, fun ⟨μ, hμ, hbnd⟩ ↦ ?_⟩
  · obtain ⟨μ₀, hμ₀, hbnd₀⟩ :=
      isComputableMap_nat_cauchyRepReal_iff.mp (ha.comp_total isComputableMap_natUnpair)
    refine ⟨fun k n m ↦ μ₀ (Nat.pair k n) m,
      hμ₀.comp (Primrec₂.natPair.to_comp.comp Computable.fst (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.snd), fun k n m ↦ ?_⟩
    simpa [Function.comp_apply, Function.uncurry] using hbnd₀ (Nat.pair k n) m
  · have hμ₀ : Computable₂ (fun s m : ℕ ↦ μ s.unpair.1 s.unpair.2 m) :=
      (hμ.comp ((Computable.fst.comp (Computable.unpair.comp Computable.fst)).pair
        ((Computable.snd.comp (Computable.unpair.comp Computable.fst)).pair Computable.snd))).to₂
    have hseq1 : IsComputableMap Representation.natRep cauchyRepReal
        (((fun s : ℕ ↦ a s.unpair.1 s.unpair.2) : ℕ → ℝ) : ℕ →. ℝ) :=
      isComputableMap_nat_cauchyRepReal_iff.mpr
        ⟨fun s m ↦ μ s.unpair.1 s.unpair.2 m, hμ₀, fun s m ↦ hbnd s.unpair.1 s.unpair.2 m⟩
    have hcomp := hseq1.comp_total isComputableMap_natPair
    have heq : ((fun s : ℕ ↦ a s.unpair.1 s.unpair.2) ∘ fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2) =
        Function.uncurry a := by
      ext ⟨k, n⟩
      simp
    rwa [heq] at hcomp

/-- **Uniform effective double-sequence limit theorem**: if `a : ℕ → ℕ → ℝ` is
`(Representation.natRep.prod Representation.natRep, cauchyRepReal)`-computable and converges
row-wise to `x : ℕ → ℝ` with a binary computable modulus `φ : ℕ → ℕ → ℕ` satisfying
`|x k - a k n| ≤ 2^{-M}` whenever `n ≥ φ k M`, then `x` is
`(Representation.natRep, cauchyRepReal)`-computable. -/
theorem isComputableMap_nat_cauchyRepReal_of_double_limit {a : ℕ → ℕ → ℝ} {x : ℕ → ℝ}
    {φ : ℕ → ℕ → ℕ}
    (ha : IsComputableMap (Representation.natRep.prod Representation.natRep) cauchyRepReal
      ((Function.uncurry a : ℕ × ℕ → ℝ) : ℕ × ℕ →. ℝ))
    (hφ : Computable₂ φ)
    (hlim : ∀ k M n : ℕ, φ k M ≤ n → |x k - a k n| ≤ (2 : ℝ) ^ (-(M : ℤ))) :
    IsComputableMap Representation.natRep cauchyRepReal (x : ℕ →. ℝ) := by
  obtain ⟨μ, hμ, hbnd⟩ := isComputableMap_nat_prod_cauchyRepReal_iff.mp ha
  let μ' : ℕ → ℕ → ℚ := fun k ℓ ↦ μ k (φ k (ℓ + 1)) (ℓ + 1)
  have hμ' : Computable₂ μ' :=
    (hμ.comp (Computable.fst.pair
      ((hφ.comp Computable.fst (Computable.succ.comp Computable.snd)).pair
        (Computable.succ.comp Computable.snd)))).to₂
  refine isComputableMap_nat_cauchyRepReal_iff.mpr ⟨μ', hμ', fun k ℓ ↦ ?_⟩
  have h1 : |x k - a k (φ k (ℓ + 1))| ≤ (2 : ℝ) ^ (-((ℓ : ℤ) + 1)) := by
    simpa [Nat.cast_add] using hlim k (ℓ + 1) (φ k (ℓ + 1)) le_rfl
  have h2 : |a k (φ k (ℓ + 1)) - (μ' k ℓ : ℝ)| ≤ (2 : ℝ) ^ (-((ℓ : ℤ) + 1)) := by
    simpa [μ', Nat.cast_add] using hbnd k (φ k (ℓ + 1)) (ℓ + 1)
  have htri :
      |x k - (μ' k ℓ : ℝ)| ≤ |x k - a k (φ k (ℓ + 1))| + |a k (φ k (ℓ + 1)) - (μ' k ℓ : ℝ)| := by
    simpa using abs_add_le (x k - a k (φ k (ℓ + 1))) (a k (φ k (ℓ + 1)) - (μ' k ℓ : ℝ))
  exact (htri.trans (add_le_add h1 h2)).trans_eq (two_zpow_succ_half_add ℓ)

/-- Rapid-modulus specialization of `isComputableMap_nat_cauchyRepReal_of_double_limit`
(`φ k M = M`): if `a : ℕ → ℕ → ℝ` is
`(Representation.natRep.prod Representation.natRep, cauchyRepReal)`-computable and satisfies
`|x k - a k n| ≤ 2^{-n}` for all `k, n : ℕ`, then `x` is
`(Representation.natRep, cauchyRepReal)`-computable. -/
theorem isComputableMap_nat_cauchyRepReal_of_abs_sub_le {a : ℕ → ℕ → ℝ} {x : ℕ → ℝ}
    (ha : IsComputableMap (Representation.natRep.prod Representation.natRep) cauchyRepReal
      ((Function.uncurry a : ℕ × ℕ → ℝ) : ℕ × ℕ →. ℝ))
    (hlim : ∀ k n : ℕ, |x k - a k n| ≤ (2 : ℝ) ^ (-(n : ℤ))) :
    IsComputableMap Representation.natRep cauchyRepReal (x : ℕ →. ℝ) :=
  isComputableMap_nat_cauchyRepReal_of_double_limit ha (φ := fun _ M ↦ M)
    Computable.snd.to₂ fun k M n hMn ↦
      (hlim k n).trans (zpow_le_zpow_right₀ (by norm_num) (by omega))

/-- For every `(Representation.natRep, cauchyRepReal)`-computable real sequence `x : ℕ → ℝ` and
every rational `q : ℚ`, the strict upper-bound index cut `{k : ℕ | x k < (q : ℝ)}` is computably
enumerable (`REPred`). -/
theorem rePred_lt_rat_of_isComputableMap_nat_cauchyRepReal {x : ℕ → ℝ}
    (hx : IsComputableMap Representation.natRep cauchyRepReal (x : ℕ →. ℝ)) (q : ℚ) :
    REPred fun k : ℕ ↦ x k < (q : ℝ) := by
  obtain ⟨μ, hμ, hbnd⟩ := isComputableMap_nat_cauchyRepReal_iff.mp hx
  let P : ℕ → ℕ → Prop := fun k m ↦ μ k m + (2⁻¹ : ℚ) ^ m < q
  have hlhs : Computable fun km : ℕ × ℕ ↦ μ km.1 km.2 + (2⁻¹ : ℚ) ^ km.2 :=
    computable_rat_add.comp hμ
      (computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ)) Computable.snd)
  obtain ⟨_, hlt_dec⟩ := computablePred_rat_lt
  have hpred : ComputablePred fun km : ℕ × ℕ ↦ P km.1 km.2 :=
    (hlt_dec.comp (hlhs.pair (Computable.const q))).computablePred
  refine (ComputablePred.rePred_exists (p := P) hpred).of_eq fun k ↦ ⟨?_, fun hlt ↦ ?_⟩
  · rintro ⟨m, hm⟩
    have hm_real : (μ k m : ℝ) + (2 : ℝ) ^ (-(m : ℤ)) < (q : ℝ) := by
      have hcast : ((μ k m + (2⁻¹ : ℚ) ^ m : ℚ) : ℝ) < (q : ℝ) := Rat.cast_lt.mpr hm
      rw [Rat.cast_add, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat] at hcast
      rwa [zpow_neg, zpow_natCast, ← inv_pow]
    have hx_le : x k ≤ (μ k m : ℝ) + (2 : ℝ) ^ (-(m : ℤ)) := by
      have h := (le_abs_self (x k - (μ k m : ℝ))).trans (hbnd k m)
      linarith
    exact hx_le.trans_lt hm_real
  · have hpos : 0 < ((q : ℝ) - x k) / 2 := by linarith
    have htend : Filter.Tendsto (fun m : ℕ ↦ ((2⁻¹ : ℝ)) ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨m, hm⟩ := ((htend.eventually (gt_mem_nhds hpos)).exists)
    refine ⟨m, (Rat.cast_lt (K := ℝ)).mp ?_⟩
    rw [Rat.cast_add, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat]
    have hbnd_m : |x k - (μ k m : ℝ)| ≤ ((2⁻¹ : ℝ)) ^ m := by
      simpa [zpow_neg, zpow_natCast, inv_pow] using hbnd k m
    have hμ_le : (μ k m : ℝ) ≤ x k + ((2⁻¹ : ℝ)) ^ m := by
      have h := (neg_abs_le (x k - (μ k m : ℝ)))
      linarith
    linarith

/-- For every `(Representation.natRep, cauchyRepReal)`-computable real sequence `x : ℕ → ℝ` and
every rational `q : ℚ`, the strict lower-bound index cut `{k : ℕ | (q : ℝ) < x k}` is computably
enumerable (`REPred`). -/
theorem rePred_rat_lt_of_isComputableMap_nat_cauchyRepReal {x : ℕ → ℝ}
    (hx : IsComputableMap Representation.natRep cauchyRepReal (x : ℕ →. ℝ)) (q : ℚ) :
    REPred fun k : ℕ ↦ (q : ℝ) < x k := by
  have hneg : IsComputableMap Representation.natRep cauchyRepReal
      (((fun k ↦ -x k) : ℕ → ℝ) : ℕ →. ℝ) :=
    isComputableMap_realNeg.comp_total hx
  refine (rePred_lt_rat_of_isComputableMap_nat_cauchyRepReal hneg (-q)).of_eq fun k ↦ ?_
  rw [Rat.cast_neg]
  exact neg_lt_neg_iff

private def enumApproxIdx (e : ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => bif decide (e n = k) then n + 1 else enumApproxIdx e k n

private lemma computable₂_enumApproxIdx {e : ℕ → ℕ} (he : Computable e) :
    Computable₂ (enumApproxIdx e) := by
  have hcond : Computable fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ decide (e p.2.1 = p.1.1) :=
    Primrec.eq.decide.to_comp.comp
      (he.comp (Computable.fst.comp Computable.snd))
      (Computable.fst.comp Computable.fst)
  have hsucc : Computable fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ p.2.1 + 1 :=
    Computable.succ.comp (Computable.fst.comp Computable.snd)
  have hrec := Computable.nat_rec (α := ℕ × ℕ) Computable.snd (Computable.const 0)
    (Computable.cond hcond hsucc (Computable.snd.comp Computable.snd)).to₂
  refine (hrec.of_eq (g := fun p : ℕ × ℕ ↦ enumApproxIdx e p.1 p.2) fun ⟨k, n⟩ ↦ ?_).to₂
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [enumApproxIdx] at ih ⊢
    rw [ih]

private def enumApproxRat (e : ℕ → ℕ) (k n : ℕ) : ℚ :=
  bif decide (enumApproxIdx e k n = 0) then 0 else (2⁻¹ : ℚ) ^ (enumApproxIdx e k n + 1)

private lemma computable₂_enumApproxRat {e : ℕ → ℕ} (he : Computable e) :
    Computable₂ (enumApproxRat e) := by
  have hidx : Computable₂ (enumApproxIdx e) := computable₂_enumApproxIdx he
  have hcond : Computable fun kn : ℕ × ℕ ↦ decide (enumApproxIdx e kn.1 kn.2 = 0) :=
    Primrec.eq.decide.to_comp.comp hidx (Computable.const 0)
  have hpow : Computable fun kn : ℕ × ℕ ↦ (2⁻¹ : ℚ) ^ (enumApproxIdx e kn.1 kn.2 + 1) :=
    computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ)) (Computable.succ.comp hidx)
  exact (Computable.cond hcond (Computable.const (0 : ℚ)) hpow).to₂

private lemma enumApproxIdx_eq_zero_of_forall_ne {e : ℕ → ℕ} {k n : ℕ}
    (hne : ∀ j, j < n → e j ≠ k) : enumApproxIdx e k n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : decide (e n = k) = false := decide_eq_false (hne n (Nat.lt_succ_self n))
    simp [enumApproxIdx, hn, ih fun j hj ↦ hne j (Nat.lt_succ_of_lt hj)]

private lemma enumApproxIdx_eq_of_inj {e : ℕ → ℕ} (hinj : Function.Injective e) {j₀ n : ℕ}
    (hle : j₀ + 1 ≤ n) : enumApproxIdx e (e j₀) n = j₀ + 1 := by
  induction n, hle using Nat.le_induction with
  | base => simp [enumApproxIdx]
  | succ m hm ih =>
    have hne : decide (e m = e j₀) = false :=
      decide_eq_false fun h ↦ absurd (hinj h) (ne_of_gt hm)
    simp [enumApproxIdx, hne, ih]

private noncomputable def enumLimitReal (e : ℕ → ℕ) (k : ℕ) : ℝ :=
  @dite ℝ (∃ j : ℕ, e j = k) (Classical.propDecidable _)
    (fun h ↦ (2 : ℝ) ^ (-(((Classical.choose h : ℕ) : ℤ) + 2))) (fun _ ↦ 0)

/-- Joint intended-domain and sharpness witness for
`isComputableMap_nat_cauchyRepReal_of_abs_sub_le` and
`rePred_rat_lt_of_isComputableMap_nat_cauchyRepReal`: there exists a
`(Representation.natRep, cauchyRepReal)`-computable sequence `x : ℕ → ℝ` whose positivity cut
`{k : ℕ | (0 : ℝ) < x k}` is computably enumerable (`REPred`) yet not decidable
(`¬ ComputablePred`). -/
theorem exists_computable_seq_not_computablePred_pos :
    ∃ x : ℕ → ℝ,
      IsComputableMap Representation.natRep cauchyRepReal (x : ℕ →. ℝ) ∧
      REPred (fun k : ℕ ↦ (0 : ℝ) < x k) ∧
      ¬ ComputablePred (fun k : ℕ ↦ (0 : ℝ) < x k) := by
  obtain ⟨A, -, hnot_comp, e, he_comp, he_inj, hrange⟩ :=
    exists_computable_injective_not_computablePred_range
  have haRat_comp : Computable₂ (enumApproxRat e) := computable₂_enumApproxRat he_comp
  have ha_comp : IsComputableMap (Representation.natRep.prod Representation.natRep) cauchyRepReal
      ((Function.uncurry (fun k n ↦ (enumApproxRat e k n : ℝ)) : ℕ × ℕ → ℝ) : ℕ × ℕ →. ℝ) :=
    isComputableMap_nat_prod_cauchyRepReal_iff.mpr
      ⟨fun k n _ ↦ enumApproxRat e k n,
        haRat_comp.comp Computable.fst (Computable.fst.comp Computable.snd),
        fun k n m ↦ by dsimp only; rw [sub_self, abs_zero]; exact zpow_nonneg (by norm_num) _⟩
  have hlim : ∀ k n : ℕ, |enumLimitReal e k - (enumApproxRat e k n : ℝ)| ≤ (2 : ℝ) ^ (-(n : ℤ)) :=
    fun k n ↦ by
      by_cases hex : ∃ j : ℕ, e j = k
      · set j₀ := Classical.choose hex
        have hj₀ : e j₀ = k := Classical.choose_spec hex
        have hx_eq : enumLimitReal e k = (2 : ℝ) ^ (-((j₀ : ℤ) + 2)) := by
          simp [enumLimitReal, hex, j₀]
        rcases lt_or_ge j₀ n with hlt | hge
        · have hidx : enumApproxIdx e k n = j₀ + 1 :=
            hj₀ ▸ enumApproxIdx_eq_of_inj he_inj (Nat.succ_le_of_lt hlt)
          have ha_eq : (enumApproxRat e k n : ℝ) = (2 : ℝ) ^ (-((j₀ : ℤ) + 2)) := by
            simp only [enumApproxRat, hidx, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              decide_false, Bool.cond_false, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat, zpow_neg,
              inv_pow]
            norm_cast
          rw [hx_eq, ha_eq, sub_self, abs_zero]
          exact zpow_nonneg (by norm_num) _
        · have hidx : enumApproxIdx e k n = 0 :=
            enumApproxIdx_eq_zero_of_forall_ne fun j hj hej ↦
              absurd (he_inj (hej.trans hj₀.symm) ▸ hj) (not_lt.mpr hge)
          rw [hx_eq, show enumApproxRat e k n = 0 by simp [enumApproxRat, hidx], Rat.cast_zero,
            sub_zero, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
          exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      · have hidx : enumApproxIdx e k n = 0 :=
          enumApproxIdx_eq_zero_of_forall_ne fun j _ hej ↦ hex ⟨j, hej⟩
        rw [show enumLimitReal e k = 0 by simp [enumLimitReal, hex],
          show enumApproxRat e k n = 0 by simp [enumApproxRat, hidx], Rat.cast_zero, sub_self,
          abs_zero]
        exact zpow_nonneg (by norm_num) _
  have hx_comp : IsComputableMap Representation.natRep cauchyRepReal
      ((enumLimitReal e : ℕ → ℝ) : ℕ →. ℝ) :=
    isComputableMap_nat_cauchyRepReal_of_abs_sub_le ha_comp hlim
  have hpos_iff : ∀ k : ℕ, (k ∈ A) ↔ (0 : ℝ) < enumLimitReal e k := fun k ↦ by
    rw [← hrange, Set.mem_range]
    by_cases hex : ∃ j : ℕ, e j = k
    · rw [show enumLimitReal e k = (2 : ℝ) ^ (-(((Classical.choose hex : ℕ) : ℤ) + 2)) by
        simp [enumLimitReal, hex]]
      exact ⟨fun _ ↦ zpow_pos (by norm_num) _, fun _ ↦ hex⟩
    · rw [show enumLimitReal e k = 0 by simp [enumLimitReal, hex]]
      exact ⟨fun h ↦ (hex h).elim, fun h ↦ absurd h (lt_irrefl 0)⟩
  exact ⟨enumLimitReal e, hx_comp,
    by simpa using rePred_rat_lt_of_isComputableMap_nat_cauchyRepReal hx_comp 0,
    fun hcp ↦ hnot_comp (hcp.of_eq fun k ↦ (hpos_iff k).symm)⟩

end EffectiveLimitsAndCuts

end Computability
