/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SignedGraph.Simple
public import PaperLib.Combinatorics.SignedGraph.Spectrum
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Sum

/-!
# Non-Complete Extended `p`-Sum (NEPS) and Cartesian Products of Signed Simple Graphs

This module formalizes the Cvetković non-complete extended `p`-sum (NEPS) of unsigned simple
graphs and its signed generalization due to Germina, Hameed, and Zaslavsky (2011), together with
the signed Cartesian (box) product and the real adjacency spectral formulas for both products.

## Main declarations

* **Unsigned NEPS**: `SimpleGraph.nepsSingle`, `SimpleGraph.nepsSingle_adj_unique`,
  `SimpleGraph.neps`, `SimpleGraph.neps_eq_biSup`, `SimpleGraph.finTwoFamily`,
  `SimpleGraph.nepsPairBoxIso`.
* **Signed NEPS & box product**: `SimpleGraph.SignedGraph.nepsSingle`,
  `SimpleGraph.SignedGraph.neps`, `SimpleGraph.SignedGraph.edgeSign_neps_of_nepsSingle`,
  `SimpleGraph.SignedGraph.boxProd`, `SimpleGraph.SignedGraph.nepsPairBoxSignedIso`,
  `SimpleGraph.SignedGraph.nepsVecPairBoxSignedIso`.
* **Spectral formulas**: `SimpleGraph.SignedGraph.adjMatrix_neps_apply`,
  `SimpleGraph.SignedGraph.charpoly_neps_eq_prod`,
  `SimpleGraph.SignedGraph.spectrumMultiset_neps_of_map_eq`,
  `SimpleGraph.SignedGraph.spectrumMultiset_neps_eq_map_eigenvalues₀`,
  `SimpleGraph.SignedGraph.AreCospectral.neps`,
  `SimpleGraph.SignedGraph.spectrumMultiset_boxProd`,
  `SimpleGraph.SignedGraph.HasSymmetricSpectrum.boxProd`.

## References

* Farzaneh Ramezani, *Some non-sign-symmetric signed graphs with symmetric spectrum*,
  arXiv:1909.06821 (2019) (source licensed under CC BY 4.0).
-/

public section
open scoped Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Unsigned Cvetković NEPS of Simple Graphs -/

section UnsignedNeps
variable {ι : Type*} {V : ι → Type*}
private theorem fin_two_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

/-- Single-basis-vector component of the Cvetković NEPS along `β : ι → Fin 2`. -/
@[expose] def nepsSingle (G : ∀ i, SimpleGraph (V i)) (β : ι → Fin 2) :
    SimpleGraph (∀ i, V i) where
  Adj u v := u ≠ v ∧ ∀ i, (β i = 0 → u i = v i) ∧ (β i = 1 → (G i).Adj (u i) (v i))
  symm := ⟨fun _ _ h ↦
    ⟨h.1.symm, fun i ↦ ⟨fun h0 ↦ ((h.2 i).1 h0).symm, fun h1 ↦ ((h.2 i).2 h1).symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem nepsSingle_def (G : ∀ i, SimpleGraph (V i)) (β : ι → Fin 2) :
    nepsSingle G β = ⟨fun u v ↦ u ≠ v ∧ ∀ i, (β i = 0 → u i = v i) ∧
      (β i = 1 → (G i).Adj (u i) (v i)), ⟨fun _ _ h ↦ ⟨h.1.symm, fun i ↦
        ⟨fun h0 ↦ ((h.2 i).1 h0).symm, fun h1 ↦ ((h.2 i).2 h1).symm⟩⟩⟩,
      ⟨fun _ h ↦ h.1 rfl⟩⟩ := rfl

@[simp, grind =] theorem nepsSingle_adj_iff (G : ∀ i, SimpleGraph (V i)) (β : ι → Fin 2)
    {u v : ∀ i, V i} : (nepsSingle G β).Adj u v ↔
      u ≠ v ∧ ∀ i, (β i = 0 → u i = v i) ∧ (β i = 1 → (G i).Adj (u i) (v i)) := Iff.rfl

@[simp] theorem nepsSingle_zero (G : ∀ i, SimpleGraph (V i)) : nepsSingle G 0 = ⊥ := by
  ext u v; exact ⟨fun ⟨hne, h⟩ ↦ hne (funext fun i ↦ (h i).1 rfl), False.elim⟩

theorem nepsSingle_adj_iff_of_ne_zero {G : ∀ i, SimpleGraph (V i)} {β : ι → Fin 2} (hβ : β ≠ 0)
    {u v : ∀ i, V i} : (nepsSingle G β).Adj u v ↔
      ∀ i, (β i = 0 → u i = v i) ∧ (β i = 1 → (G i).Adj (u i) (v i)) :=
  ⟨And.right, fun h ↦ ⟨by obtain ⟨i, hi⟩ := Function.ne_iff.mp hβ; exact fun huv ↦
    ((h i).2 ((fin_two_eq_zero_or_one (β i)).resolve_left hi)).ne (congrFun huv i), h⟩⟩

private theorem nepsSingle_eq_one_iff {G : ∀ i, SimpleGraph (V i)} {β : ι → Fin 2}
    {u v : ∀ i, V i} (h : (nepsSingle G β).Adj u v) (i : ι) : β i = 1 ↔ u i ≠ v i := by
  rcases fin_two_eq_zero_or_one (β i) with h0 | h1 <;>
    [simp [h0, (h.2 i).1 h0]; simp [h1, ((h.2 i).2 h1).ne]]

/-- Distinct basis vectors yield edge-disjoint `nepsSingle` graphs. -/
theorem nepsSingle_adj_unique {G : ∀ i, SimpleGraph (V i)} {β₁ β₂ : ι → Fin 2} {u v : ∀ i, V i}
    (h₁ : (nepsSingle G β₁).Adj u v) (h₂ : (nepsSingle G β₂).Adj u v) : β₁ = β₂ := by
  funext i; have hiff := (nepsSingle_eq_one_iff h₁ i).trans (nepsSingle_eq_one_iff h₂ i).symm
  rcases fin_two_eq_zero_or_one (β₁ i) with ha0 | ha1 <;>
    rcases fin_two_eq_zero_or_one (β₂ i) with hb0 | hb1 <;> simp_all

/-- Non-complete extended `p`-sum (NEPS) of `G : ∀ i, SimpleGraph (V i)` with basis `B`. -/
@[expose] def neps (G : ∀ i, SimpleGraph (V i)) (B : Finset (ι → Fin 2)) :
    SimpleGraph (∀ i, V i) where
  Adj u v := ∃ β ∈ B, (nepsSingle G β).Adj u v
  symm := ⟨fun _ _ ⟨β, hβ, h⟩ ↦ ⟨β, hβ, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ ↦ h.ne rfl⟩

theorem neps_def (G : ∀ i, SimpleGraph (V i)) (B : Finset (ι → Fin 2)) :
    neps G B = ⟨fun u v ↦ ∃ β ∈ B, (nepsSingle G β).Adj u v,
      ⟨fun _ _ ⟨β, hβ, h⟩ ↦ ⟨β, hβ, h.symm⟩⟩, ⟨fun _ ⟨_, _, h⟩ ↦ h.ne rfl⟩⟩ := rfl

@[simp, grind =] theorem neps_adj_iff (G : ∀ i, SimpleGraph (V i)) (B : Finset (ι → Fin 2))
    {u v : ∀ i, V i} : (neps G B).Adj u v ↔ ∃ β ∈ B, (nepsSingle G β).Adj u v := Iff.rfl

theorem neps_eq_biSup (G : ∀ i, SimpleGraph (V i)) (B : Finset (ι → Fin 2)) :
    neps G B = ⨆ β ∈ B, nepsSingle G β := by ext u v; simp only [neps_adj_iff, iSup_adj]; tauto
end UnsignedNeps

section UnsignedNepsBoxIso
universe u v

/-- Dependent two-element family over `![V₁, V₂] : Fin 2 → Type u`. -/
@[expose] def finTwoFamily {C : Type u → Type v} {V₁ V₂ : Type u} (x₁ : C V₁) (x₂ : C V₂) :
    ∀ i : Fin 2, C (![V₁, V₂] i)
  | ⟨0, _⟩ => x₁
  | ⟨1, _⟩ => x₂

@[simp] theorem finTwoFamily_zero {C : Type u → Type v} {V₁ V₂ : Type u} (x₁ : C V₁)
    (x₂ : C V₂) : finTwoFamily x₁ x₂ 0 = x₁ := rfl

@[simp] theorem finTwoFamily_one {C : Type u → Type v} {V₁ V₂ : Type u} (x₁ : C V₁)
    (x₂ : C V₂) : finTwoFamily x₁ x₂ 1 = x₂ := rfl

/-- Graph isomorphism between the two-factor NEPS on `{![0, 1], ![1, 0]}` and `G₁ □ G₂`. -/
def nepsPairBoxIso {V₁ V₂ : Type u} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    neps (finTwoFamily G₁ G₂) ({![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2)) ≃g G₁ □ G₂ where
  toFun x := (x 0, x 1)
  invFun p := finTwoFamily (C := id) p.1 p.2
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    have h01 : (![0, 1] : Fin 2 → Fin 2) ≠ 0 := by decide
    have h10 : (![1, 0] : Fin 2 → Fin 2) ≠ 0 := by decide
    simp only [boxProd_adj, neps_adj_iff, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left, nepsSingle_adj_iff_of_ne_zero h01,
      nepsSingle_adj_iff_of_ne_zero h10, Fin.forall_fin_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, finTwoFamily_zero, finTwoFamily_one, one_ne_zero, zero_ne_one,
      IsEmpty.forall_iff, forall_true_left, and_true, true_and]; tauto

@[simp] theorem nepsPairBoxIso_apply {V₁ V₂ : Type u} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x : ∀ i : Fin 2, ![V₁, V₂] i) : nepsPairBoxIso G₁ G₂ x = (x 0, x 1) := by rfl

@[simp] theorem nepsPairBoxIso_symm_apply {V₁ V₂ : Type u} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (p : V₁ × V₂) :
    (nepsPairBoxIso G₁ G₂).symm p = finTwoFamily (C := id) p.1 p.2 := by rfl
end UnsignedNepsBoxIso

namespace SignedGraph

/-! ### 2. Signed NEPS and Signed Cartesian (Box) Product -/

section SignedNeps
variable {ι : Type*} [Fintype ι] {V : ι → Type*}

/-- Single-basis-vector signed NEPS of `S : ∀ i, SignedGraph (V i)` along `β : ι → Fin 2`. -/
@[expose] def nepsSingle (S : ∀ i, SignedGraph (V i)) (β : ι → Fin 2) :
    SignedGraph (∀ i, V i) where
  ground := SimpleGraph.nepsSingle (fun i ↦ (S i).ground) β
  sign e := ∏ i : ι, if h1 : β i = 1 then (S i).sign ⟨Sym2.map (fun u ↦ u i) e.val,
    Sym2.ind (fun _ _ h ↦ (S i).ground.mem_edgeSet.mpr ((h.2 i).2 h1)) e.val e.property⟩ else 1

theorem nepsSingle_def (S : ∀ i, SignedGraph (V i)) (β : ι → Fin 2) :
    nepsSingle S β = ⟨SimpleGraph.nepsSingle (fun i ↦ (S i).ground) β, fun e ↦
      ∏ i : ι, if h1 : β i = 1 then (S i).sign ⟨Sym2.map (fun u ↦ u i) e.val,
        Sym2.ind (fun _ _ h ↦ (S i).ground.mem_edgeSet.mpr
            ((h.2 i).2 h1)) e.val e.property⟩ else 1⟩ := rfl

@[simp, grind =] theorem ground_nepsSingle (S : ∀ i, SignedGraph (V i)) (β : ι → Fin 2) :
    (nepsSingle S β).ground = SimpleGraph.nepsSingle (fun i ↦ (S i).ground) β := rfl

@[simp, grind =] theorem edgeSign_nepsSingle (S : ∀ i, SignedGraph (V i)) (β : ι → Fin 2)
    {u v : ∀ i, V i} (h : (SimpleGraph.nepsSingle (fun i ↦ (S i).ground) β).Adj u v) :
    (nepsSingle S β).edgeSign h =
      ∏ i : ι, if h1 : β i = 1 then (S i).edgeSign ((h.2 i).2 h1) else 1 := rfl

/-- Signed non-complete extended `p`-sum (NEPS) of `S : ∀ i, SignedGraph (V i)` with basis `B`. -/
@[expose] noncomputable def neps (S : ∀ i, SignedGraph (V i)) (B : Finset (ι → Fin 2)) :
    SignedGraph (∀ i, V i) where
  ground := SimpleGraph.neps (fun i ↦ (S i).ground) B
  sign e :=
    let he : ∃ β ∈ B, e.val ∈ (SimpleGraph.nepsSingle (fun i ↦ (S i).ground) β).edgeSet :=
      Sym2.ind (fun _ _ h ↦ h) e.val e.property
    (nepsSingle S (Classical.choose he)).sign ⟨e.val, (Classical.choose_spec he).2⟩

theorem neps_def (S : ∀ i, SignedGraph (V i)) (B : Finset (ι → Fin 2)) :
    neps S B = ⟨SimpleGraph.neps (fun i ↦ (S i).ground) B, fun e ↦
      let he : ∃ β ∈ B, e.val ∈ (SimpleGraph.nepsSingle (fun i ↦ (S i).ground) β).edgeSet :=
        Sym2.ind (fun _ _ h ↦ h) e.val e.property
      (nepsSingle S (Classical.choose he)).sign ⟨e.val, (Classical.choose_spec he).2⟩⟩ := rfl

@[simp, grind =] theorem ground_neps (S : ∀ i, SignedGraph (V i)) (B : Finset (ι → Fin 2)) :
    (neps S B).ground = SimpleGraph.neps (fun i ↦ (S i).ground) B := rfl

/-- On any edge arising from `β ∈ B`, `neps S B` agrees in sign with `nepsSingle S β`. -/
theorem edgeSign_neps_of_nepsSingle (S : ∀ i, SignedGraph (V i)) {B : Finset (ι → Fin 2)}
    {β : ι → Fin 2} (hβ : β ∈ B) {u v : ∀ i, V i}
    (h : (SimpleGraph.nepsSingle (fun i ↦ (S i).ground) β).Adj u v) :
    (neps S B).edgeSign ⟨β, hβ, h⟩ = (nepsSingle S β).edgeSign h := by
  let he : ∃ γ ∈ B, s(u, v) ∈ (SimpleGraph.nepsSingle (fun i ↦ (S i).ground) γ).edgeSet :=
    ⟨β, hβ, h⟩
  have hc : ∀ (γ : ι → Fin 2) (hγ : s(u, v) ∈
      (SimpleGraph.nepsSingle (fun i ↦ (S i).ground) γ).edgeSet), γ = β →
      (nepsSingle S γ).sign ⟨s(u, v), hγ⟩ = (nepsSingle S β).sign ⟨s(u, v), h⟩ := by
    rintro _ _ rfl; rfl
  exact hc _ (Classical.choose_spec he).2
    (SimpleGraph.nepsSingle_adj_unique (Classical.choose_spec he).2 h)

theorem edgeSign_neps_eq_edgeSign_nepsSingle (S : ∀ i, SignedGraph (V i)) {B : Finset (ι → Fin 2)}
    {β : ι → Fin 2} (hβ : β ∈ B) {u v : ∀ i, V i}
    (h : (SimpleGraph.nepsSingle (fun i ↦ (S i).ground) β).Adj u v)
    (hB : (neps S B).ground.Adj u v) : (neps S B).edgeSign hB = (nepsSingle S β).edgeSign h :=
  edgeSign_neps_of_nepsSingle S hβ h

@[simp] theorem neps_toAllPos (G : ∀ i, SimpleGraph (V i)) (B : Finset (ι → Fin 2)) :
    neps (fun i ↦ (G i).toAllPos) B = (SimpleGraph.neps G B).toAllPos :=
  ext_edgeSign rfl fun _ _ ⟨β, hβ, h⟩ h₂ ↦ by
    rw [edgeSign_neps_of_nepsSingle _ hβ h, edgeSign_nepsSingle,
      edgeSign_toAllPos (SimpleGraph.neps G B) h₂]
    exact Finset.prod_eq_one fun _ _ ↦ by split_ifs <;> rfl
end SignedNeps

section BoxProd
variable {V₁ V₂ : Type*}

/-- Signed Cartesian (box) product `S₁.boxProd S₂` on `V₁ × V₂`. -/
@[expose] noncomputable def boxProd (S₁ : SignedGraph V₁) (S₂ : SignedGraph V₂) :
    SignedGraph (V₁ × V₂) where
  ground := S₁.ground □ S₂.ground
  sign e := by
    classical
    exact if h₁ : Sym2.map Prod.fst e.val ∈ S₁.ground.edgeSet then
      S₁.sign ⟨Sym2.map Prod.fst e.val, h₁⟩ else S₂.sign ⟨Sym2.map Prod.snd e.val,
      Sym2.ind (fun _ _ hxy hn ↦ hxy.elim (fun h ↦ absurd (S₁.ground.mem_edgeSet.mpr h.1) hn)
        (fun h ↦ S₂.ground.mem_edgeSet.mpr h.1)) e.val e.property h₁⟩

theorem boxProd_def (S₁ : SignedGraph V₁) (S₂ : SignedGraph V₂) :
    S₁.boxProd S₂ = ⟨S₁.ground □ S₂.ground, fun e ↦ by
      classical
      exact if h₁ : Sym2.map Prod.fst e.val ∈ S₁.ground.edgeSet then
        S₁.sign ⟨Sym2.map Prod.fst e.val, h₁⟩ else S₂.sign ⟨Sym2.map Prod.snd e.val,
        Sym2.ind (fun _ _ hxy hn ↦ hxy.elim (fun h ↦ absurd (S₁.ground.mem_edgeSet.mpr h.1) hn)
          (fun h ↦ S₂.ground.mem_edgeSet.mpr h.1)) e.val e.property h₁⟩⟩ := rfl

@[simp, grind =] theorem ground_boxProd (S₁ : SignedGraph V₁) (S₂ : SignedGraph V₂) :
    (S₁.boxProd S₂).ground = S₁.ground □ S₂.ground := rfl

@[simp, grind =] theorem edgeSign_boxProd_left (S₁ : SignedGraph V₁) (S₂ : SignedGraph V₂)
    {a₁ a₂ : V₁} (b : V₂) (h : S₁.ground.Adj a₁ a₂) :
    (S₁.boxProd S₂).edgeSign (u := (a₁, b)) (v := (a₂, b)) (.inl ⟨h, rfl⟩) = S₁.edgeSign h := by
  classical
  have hmem : s(a₁, a₂) ∈ S₁.ground.edgeSet := S₁.ground.mem_edgeSet.mpr h
  change (if h₁ : s(a₁, a₂) ∈ S₁.ground.edgeSet then S₁.sign ⟨s(a₁, a₂), h₁⟩ else _) = _
  split_ifs; rfl

@[simp, grind =] theorem edgeSign_boxProd_right (S₁ : SignedGraph V₁) (S₂ : SignedGraph V₂)
    (a : V₁) {b₁ b₂ : V₂} (h : S₂.ground.Adj b₁ b₂) :
    (S₁.boxProd S₂).edgeSign (u := (a, b₁)) (v := (a, b₂)) (.inr ⟨h, rfl⟩) = S₂.edgeSign h := by
  classical
  have hnot : s(a, a) ∉ S₁.ground.edgeSet := S₁.ground.loopless.irrefl a
  change (if h₁ : s(a, a) ∈ S₁.ground.edgeSet then S₁.sign ⟨s(a, a), h₁⟩ else _) = _
  split_ifs; rfl

@[simp] theorem boxProd_toAllPos (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    G₁.toAllPos.boxProd G₂.toAllPos = (G₁ □ G₂).toAllPos :=
  ext_edgeSign rfl fun ⟨_, _⟩ ⟨_, _⟩ h₁ _ ↦ by
    rcases h₁ with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · cases hb; exact (edgeSign_boxProd_left _ _ _ ha).trans rfl
    · cases ha; exact (edgeSign_boxProd_right _ _ _ hb).trans rfl

@[simp] theorem boxProd_toAllNeg (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    G₁.toAllNeg.boxProd G₂.toAllNeg = (G₁ □ G₂).toAllNeg :=
  ext_edgeSign rfl fun ⟨_, _⟩ ⟨_, _⟩ h₁ _ ↦ by
    rcases h₁ with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · cases hb; exact (edgeSign_boxProd_left _ _ _ ha).trans rfl
    · cases ha; exact (edgeSign_boxProd_right _ _ _ hb).trans rfl

@[simp] theorem boxProd_neg (S₁ : SignedGraph V₁) (S₂ : SignedGraph V₂) :
    (-S₁).boxProd (-S₂) = -(S₁.boxProd S₂) :=
  ext_edgeSign rfl fun ⟨a₁, b₁⟩ ⟨_, _⟩ h₁ h₂ ↦ by
    rcases h₁ with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · cases hb; rw [edgeSign_boxProd_left (-S₁) (-S₂) b₁ ha, edgeSign_neg,
        (S₁.boxProd S₂).edgeSign_neg h₂, edgeSign_boxProd_left S₁ S₂ b₁ ha]
    · cases ha; rw [edgeSign_boxProd_right (-S₁) (-S₂) a₁ hb, edgeSign_neg,
        (S₁.boxProd S₂).edgeSign_neg h₂, edgeSign_boxProd_right S₁ S₂ a₁ hb]
end BoxProd

section NepsPairBoxSignedIso
universe u

/-- Signed isomorphism between the two-factor signed NEPS on `{![0, 1], ![1, 0]}` and
`S₁.boxProd S₂`. -/
noncomputable def nepsPairBoxSignedIso {V₁ V₂ : Type u} (S₁ : SignedGraph V₁)
    (S₂ : SignedGraph V₂) :
    SignedIso (neps (finTwoFamily S₁ S₂) ({![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2)))
      (S₁.boxProd S₂) where
  toIso := ⟨(SimpleGraph.nepsPairBoxIso S₁.ground S₂.ground).toEquiv, fun {x y} ↦ by
    have hG : (fun i : Fin 2 ↦ (finTwoFamily S₁ S₂ i).ground) =
        finTwoFamily S₁.ground S₂.ground := by funext i; fin_cases i <;> rfl
    change (S₁.ground □ S₂.ground).Adj (x 0, x 1) (y 0, y 1) ↔
      (SimpleGraph.neps (fun i ↦ (finTwoFamily S₁ S₂ i).ground) _).Adj x y
    rw [hG]; exact (SimpleGraph.nepsPairBoxIso S₁.ground S₂.ground).map_rel_iff'⟩
  map_edgeSign' {x y} h := by
    rcases h with ⟨β, hβ, hβadj⟩
    rw [edgeSign_neps_of_nepsSingle _ hβ hβadj, edgeSign_nepsSingle, Fin.prod_univ_two]
    rcases Finset.mem_insert.mp hβ with rfl | hβ'
    · have h0 : x 0 = y 0 := (hβadj.2 0).1 rfl
      have h1 : S₂.ground.Adj (x 1) (y 1) := (hβadj.2 1).2 rfl
      rw [dite_eq_right_of_eq_false (eq_false (by decide : ¬(![0, 1] : Fin 2 → Fin 2) 0 = 1)),
        dite_eq_left_of_eq_true (eq_true (by decide : (![0, 1] : Fin 2 → Fin 2) 1 = 1)), one_mul]
      exact ((S₁.boxProd S₂).edgeSign_congr (u₁ := (x 0, x 1)) (v₁ := (y 0, y 1))
        (u₂ := (x 0, x 1)) (v₂ := (x 0, y 1)) rfl (Prod.ext h0.symm rfl)
        (.inr ⟨h1, h0⟩) (.inr ⟨h1, rfl⟩)).trans (edgeSign_boxProd_right S₁ S₂ (x 0) h1)
    · obtain rfl := Finset.mem_singleton.mp hβ'
      have h0 : S₁.ground.Adj (x 0) (y 0) := (hβadj.2 0).2 rfl
      have h1 : x 1 = y 1 := (hβadj.2 1).1 rfl
      rw [dite_eq_left_of_eq_true (eq_true (by decide : (![1, 0] : Fin 2 → Fin 2) 0 = 1)),
        dite_eq_right_of_eq_false (eq_false (by decide : ¬(![1, 0] : Fin 2 → Fin 2) 1 = 1)),
        mul_one]
      exact ((S₁.boxProd S₂).edgeSign_congr (u₁ := (x 0, x 1)) (v₁ := (y 0, y 1))
        (u₂ := (x 0, x 1)) (v₂ := (y 0, x 1)) rfl (Prod.ext rfl h1.symm)
        (.inl ⟨h0, h1⟩) (.inl ⟨h0, rfl⟩)).trans (edgeSign_boxProd_left S₁ S₂ (x 1) h0)

@[simp] theorem nepsPairBoxSignedIso_apply {V₁ V₂ : Type u} (S₁ : SignedGraph V₁)
    (S₂ : SignedGraph V₂) (x : ∀ i : Fin 2, ![V₁, V₂] i) :
    nepsPairBoxSignedIso S₁ S₂ x = (x 0, x 1) := by rfl

private noncomputable def nepsVecFinTwoSignedIso {V : Type*} (S₁ S₂ : SignedGraph V)
    (B : Finset (Fin 2 → Fin 2)) :
    SignedIso (neps ![S₁, S₂] B) (neps (finTwoFamily S₁ S₂) B) where
  toIso := ⟨⟨fun x ↦ finTwoFamily (C := id) (x 0) (x 1), fun y ↦ ![y 0, y 1],
    fun x ↦ by funext i; fin_cases i <;> rfl, fun y ↦ by funext i; fin_cases i <;> rfl⟩,
    fun {x y} ↦ by
      simp only [ground_neps, SimpleGraph.neps_adj_iff, SimpleGraph.nepsSingle_adj_iff,
        Function.ne_iff, Fin.exists_fin_two, Fin.forall_fin_two]; rfl⟩
  map_edgeSign' {x y} h := by
    rcases h with ⟨β, hβ, h⟩
    have h' : (SimpleGraph.nepsSingle (fun i ↦ (finTwoFamily S₁ S₂ i).ground) β).Adj
        (finTwoFamily (C := id) (x 0) (x 1)) (finTwoFamily (C := id) (y 0) (y 1)) := by
      rw [SimpleGraph.nepsSingle_adj_iff] at h ⊢
      simp only [Function.ne_iff, Fin.exists_fin_two, Fin.forall_fin_two] at h ⊢; exact h
    rw [edgeSign_neps_of_nepsSingle _ hβ h, edgeSign_neps_eq_edgeSign_nepsSingle _ hβ h',
      edgeSign_nepsSingle, edgeSign_nepsSingle, Fin.prod_univ_two, Fin.prod_univ_two]; rfl

/-- Homogeneous two-factor specialization of `nepsPairBoxSignedIso` for `![S₁, S₂]`. -/
noncomputable def nepsVecPairBoxSignedIso {V : Type*} (S₁ S₂ : SignedGraph V) :
    SignedIso (neps ![S₁, S₂] ({![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2))) (S₁.boxProd S₂) :=
  (nepsVecFinTwoSignedIso S₁ S₂ _).trans (nepsPairBoxSignedIso S₁ S₂)

@[simp] theorem nepsVecPairBoxSignedIso_apply {V : Type*} (S₁ S₂ : SignedGraph V)
    (x : Fin 2 → V) : nepsVecPairBoxSignedIso S₁ S₂ x = (x 0, x 1) := by rfl
end NepsPairBoxSignedIso

/-! ### 3. Germina–Hameed–Zaslavsky Adjacency Matrix and Eigenvalue Formulas -/

section NepsSpectrum
private theorem units_int_prod_cast {α R : Type*} [CommRing R] (s : Finset α) (f : α → ℤˣ) :
    (((∏ a ∈ s, f a : ℤˣ) : ℤ) : R) = ∏ a ∈ s, ((f a : ℤ) : R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Units.val_mul, Int.cast_mul, ih]

/-- Entrywise Kronecker-power expansion of `(neps S B).adjMatrix R` when `0 ∉ B`. -/
theorem adjMatrix_neps_apply {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (S : ∀ i, SignedGraph (V i)) {B : Finset (ι → Fin 2)}
    (hB0 : (0 : ι → Fin 2) ∉ B) (R : Type*) [CommRing R] (u v : ∀ i, V i) :
    (neps S B).adjMatrix R u v =
      ∑ β ∈ B, ∏ i : ι, (((S i).adjMatrix R) ^ (β i : ℕ)) (u i) (v i) := by
  have hterm : ∀ β ∈ B, ∏ i : ι, (((S i).adjMatrix R) ^ (β i : ℕ)) (u i) (v i) =
      by classical exact if h : (SimpleGraph.nepsSingle (fun i ↦ (S i).ground) β).Adj u v then
        (((nepsSingle S β).edgeSign h : ℤ) : R) else 0 := fun β hβ ↦ by
    classical
    split_ifs with hadj
    · rw [edgeSign_nepsSingle, units_int_prod_cast]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rcases fin_two_eq_zero_or_one (β i) with hi0 | hi1
      · rw [dite_eq_right_of_eq_false (eq_false fun h1 : β i = 1 ↦
            absurd (hi0.symm.trans h1) (by decide)), Units.val_one, Int.cast_one, hi0,
          Fin.val_zero, pow_zero, (hadj.2 i).1 hi0, Matrix.one_apply_eq]
      · let hu := (hadj.2 i).2 hi1
        have hp : (((S i).adjMatrix R) ^ (β i : ℕ)) (u i) (v i) = ((S i).edgeSign hu : R) := by
          rw [hi1, Fin.val_one, pow_one, (S i).adjMatrix_apply_of_adj R hu]
        rw [hp, dite_eq_left_of_eq_true (eq_true hi1)]
    · rw [SimpleGraph.nepsSingle_adj_iff_of_ne_zero (fun h0 ↦ hB0 (h0 ▸ hβ))] at hadj
      push Not at hadj; obtain ⟨i, hi⟩ := hadj; refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rcases fin_two_eq_zero_or_one (β i) with hi0 | hi1
      · rw [hi0, Fin.val_zero, pow_zero,
          Matrix.one_apply_ne fun heq ↦ absurd (hi0.symm.trans (hi fun _ ↦ heq).1) (by decide)]
      · rw [hi1, Fin.val_one, pow_one, (S i).adjMatrix_apply_of_not_adj R
          (hi fun h0 ↦ absurd (hi1.symm.trans h0) (by decide)).2]
  classical
  by_cases h : (neps S B).ground.Adj u v
  · rw [(neps S B).adjMatrix_apply_of_adj R h]; rcases h with ⟨β₀, hβ₀, hadj₀⟩
    rw [Finset.sum_eq_single β₀]
    · rw [hterm β₀ hβ₀]; split_ifs; rw [edgeSign_neps_of_nepsSingle S hβ₀ hadj₀]
    · intro β hβ hne; rw [hterm β hβ]; split_ifs with hadj
      exacts [absurd (SimpleGraph.nepsSingle_adj_unique hadj hadj₀) hne, rfl]
    · exact fun hnot ↦ absurd hβ₀ hnot
  · rw [(neps S B).adjMatrix_apply_of_not_adj R h]; symm
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    rw [hterm β hβ]; split_ifs with hadj; exacts [absurd ⟨β, hβ, hadj⟩ h, rfl]

private theorem matrix_pow_fin_two_conj_hermitian {W : Type*} [Fintype W] [DecidableEq W]
    {A : Matrix W W ℝ} (hA : A.IsHermitian) (b : Fin 2) :
    A ^ (b : ℕ) = (hA.eigenvectorUnitary : Matrix W W ℝ) *
        Matrix.diagonal (fun x ↦ (hA.eigenvalues x) ^ (b : ℕ)) *
        star (hA.eigenvectorUnitary : Matrix W W ℝ) := by
  fin_cases b
  · simp only [pow_zero, Matrix.diagonal_one, mul_one]
    exact (Unitary.coe_mul_star_self hA.eigenvectorUnitary).symm
  · simpa [Fin.mk_one, Fin.val_one, pow_one, Unitary.conjStarAlgAut_apply] using
      hA.spectral_theorem

section FiniteIndex
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, Fintype (V i)]

/-- Real characteristic polynomial of `neps S B` (`0 ∉ B`) factored over vertex tuples. -/
theorem charpoly_neps_eq_prod [∀ i, DecidableEq (V i)] (S : ∀ i, SignedGraph (V i))
    {B : Finset (ι → Fin 2)} (hB0 : (0 : ι → Fin 2) ∉ B) :
    (neps S B).charpoly = ∏ w : (∀ i, V i), (Polynomial.X - Polynomial.C (∑ β ∈ B,
      ∏ i : ι, (((S i).isHermitian_adjMatrix_real.eigenvalues (w i)) ^ (β i : ℕ)))) := by
  classical
  let hA : ∀ i, ((S i).adjMatrix ℝ).IsHermitian := fun i ↦ (S i).isHermitian_adjMatrix_real
  let Ui : ∀ i, Matrix (V i) (V i) ℝ := fun i ↦ (hA i).eigenvectorUnitary
  let Uis : ∀ i, Matrix (V i) (V i) ℝ := fun i ↦ star (Ui i)
  let U : Matrix (∀ i, V i) (∀ i, V i) ℝ := Matrix.of fun u w ↦ ∏ i : ι, Ui i (u i) (w i)
  let Uinv : Matrix (∀ i, V i) (∀ i, V i) ℝ := Matrix.of fun w v ↦ ∏ i : ι, Uis i (w i) (v i)
  let Λ : (∀ i, V i) → ℝ := fun w ↦ ∑ β ∈ B, ∏ i : ι, ((hA i).eigenvalues (w i)) ^ (β i : ℕ)
  have hUinvU : Uinv * U = 1 := by
    ext w₁ w₂; simp only [Matrix.mul_apply, Uinv, U, Matrix.of_apply, ← Finset.prod_mul_distrib,
      ← Fintype.prod_sum (fun i y ↦ Uis i (w₁ i) y * Ui i y (w₂ i))]
    have h1 : ∀ i : ι, (∑ x : V i, Uis i (w₁ i) x * Ui i x (w₂ i)) =
        (1 : Matrix (V i) (V i) ℝ) (w₁ i) (w₂ i) := fun i ↦ by
      rw [← Matrix.mul_apply]; exact congrArg (fun M : Matrix (V i) (V i) ℝ ↦ M (w₁ i) (w₂ i))
        (Unitary.coe_star_mul_self (hA i).eigenvectorUnitary)
    simp only [h1]; by_cases hw : w₁ = w₂
    · subst hw; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hw; rw [Matrix.one_apply_ne hw]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)
  have hAdiag : (neps S B).adjMatrix ℝ = U * Matrix.diagonal Λ * Uinv := by
    ext u v; rw [adjMatrix_neps_apply S hB0 ℝ u v, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, U, Uinv, Λ, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [← Finset.prod_mul_distrib, ← Fintype.prod_sum
      (fun i y ↦ Ui i (u i) y * (((hA i).eigenvalues y) ^ (β i : ℕ)) * Uis i y (v i))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [matrix_pow_fin_two_conj_hermitian (hA i) (β i), Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Ui, Uis]
  rw [(neps S B).charpoly_eq_charpoly, hAdiag, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    hUinvU, Matrix.one_mul, Matrix.charpoly_diagonal]

theorem spectrumMultiset_neps_eq_map_eigenvalues [∀ i, DecidableEq (V i)]
    (S : ∀ i, SignedGraph (V i)) {B : Finset (ι → Fin 2)} (hB0 : (0 : ι → Fin 2) ∉ B) :
    (neps S B).spectrumMultiset = Finset.univ.val.map fun w : (∀ i, V i) ↦
      ∑ β ∈ B, ∏ i : ι, (((S i).isHermitian_adjMatrix_real.eigenvalues (w i)) ^ (β i : ℕ)) := by
  rw [spectrumMultiset_def, charpoly_neps_eq_prod S hB0, Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]

private theorem exists_equiv_of_univ_map_eq {α β γ : Type*} [Fintype α] [Fintype β]
    {f : α → γ} {g : β → γ} (h : (Finset.univ : Finset α).val.map f =
      (Finset.univ : Finset β).val.map g) : ∃ σ : α ≃ β, ∀ a : α, f a = g (σ a) := by
  classical
  have hcard : ∀ c : γ, Fintype.card {a : α // f a = c} = Fintype.card {b : β // g b = c} :=
    fun c ↦ by
      have hc := congrArg (Multiset.count c) h
      simp only [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def,
        eq_comm (a := c)] at hc
      rwa [Fintype.card_subtype, Fintype.card_subtype]
  let e : ∀ c : γ, {a : α // f a = c} ≃ {b : β // g b = c} :=
    fun c ↦ Fintype.equivOfCardEq (hcard c)
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)),
    fun a ↦ ((e (f a)) ⟨a, rfl⟩).property.symm⟩

private theorem map_univ_val_equiv {α β γ : Type*} [Fintype α] [Fintype β] (σ : α ≃ β)
    (k : β → γ) :
    (Finset.univ : Finset α).val.map (fun a ↦ k (σ a)) = (Finset.univ : Finset β).val.map k := by
  classical
  ext c; simp only [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def]
  exact Finset.card_bij (fun a _ ↦ σ a) (fun a ha ↦ by simpa using ha)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun b hb ↦ ⟨σ.symm b, by simpa using hb, σ.apply_symm_apply b⟩)

/-- Basis-independent Germina–Hameed–Zaslavsky eigenvalue multiset formula for `neps S B`. -/
theorem spectrumMultiset_neps_of_map_eq (S : ∀ i, SignedGraph (V i)) {B : Finset (ι → Fin 2)}
    (hB0 : (0 : ι → Fin 2) ∉ B) (eig : ∀ i, Fin (Fintype.card (V i)) → ℝ)
    (heig : ∀ i, Finset.univ.val.map (eig i) = (S i).spectrumMultiset) :
    (neps S B).spectrumMultiset = Finset.univ.val.map fun j : (∀ i, Fin (Fintype.card (V i))) ↦
      ∑ β ∈ B, ∏ i : ι, (eig i (j i)) ^ (β i : ℕ) := by
  classical
  have hspec_i : ∀ i,
      (Finset.univ : Finset (V i)).val.map (S i).isHermitian_adjMatrix_real.eigenvalues =
        (Finset.univ : Finset (Fin (Fintype.card (V i)))).val.map (eig i) := fun i ↦ by
    rw [heig i, spectrumMultiset_def, (S i).charpoly_eq_charpoly]
    simpa using ((S i).isHermitian_adjMatrix_real.roots_charpoly_eq_eigenvalues).symm
  choose σ hσ using fun i ↦ exists_equiv_of_univ_map_eq (hspec_i i)
  rw [spectrumMultiset_neps_eq_map_eigenvalues S hB0]; simp only [hσ]
  exact map_univ_val_equiv (Equiv.piCongrRight σ)
    (fun j : (∀ i, Fin (Fintype.card (V i))) ↦ ∑ β ∈ B, ∏ i : ι, (eig i (j i)) ^ (β i : ℕ))

theorem charpoly_neps_of_map_eq (S : ∀ i, SignedGraph (V i)) {B : Finset (ι → Fin 2)}
    (hB0 : (0 : ι → Fin 2) ∉ B) (eig : ∀ i, Fin (Fintype.card (V i)) → ℝ)
    (heig : ∀ i, Finset.univ.val.map (eig i) = (S i).spectrumMultiset) :
    (neps S B).charpoly = ∏ j : (∀ i, Fin (Fintype.card (V i))),
      (Polynomial.X - Polynomial.C (∑ β ∈ B, ∏ i : ι, (eig i (j i)) ^ (β i : ℕ))) := by
  rw [(neps S B).charpoly_eq_prod_spectrumMultiset,
    spectrumMultiset_neps_of_map_eq S hB0 eig heig, Multiset.map_map,
    Finset.prod_eq_multiset_prod]; rfl

theorem spectrumMultiset_neps_eq_map_eigenvalues₀ [∀ i, DecidableEq (V i)]
    (S : ∀ i, SignedGraph (V i)) {B : Finset (ι → Fin 2)} (hB0 : (0 : ι → Fin 2) ∉ B) :
    (neps S B).spectrumMultiset = Finset.univ.val.map fun j : (∀ i, Fin (Fintype.card (V i))) ↦
      ∑ β ∈ B, ∏ i : ι, (((S i).isHermitian_adjMatrix_real.eigenvalues₀ (j i)) ^ (β i : ℕ)) :=
  spectrumMultiset_neps_of_map_eq S hB0 (fun i ↦ (S i).isHermitian_adjMatrix_real.eigenvalues₀)
    fun i ↦ ((S i).spectrumMultiset_eq_eigenvalues₀).symm

theorem charpoly_neps_eq_prod_eigenvalues₀ [∀ i, DecidableEq (V i)]
    (S : ∀ i, SignedGraph (V i)) {B : Finset (ι → Fin 2)} (hB0 : (0 : ι → Fin 2) ∉ B) :
    (neps S B).charpoly = ∏ j : (∀ i, Fin (Fintype.card (V i))), (Polynomial.X - Polynomial.C
      (∑ β ∈ B, ∏ i : ι, (((S i).isHermitian_adjMatrix_real.eigenvalues₀ (j i)) ^ (β i : ℕ)))) :=
  charpoly_neps_of_map_eq S hB0 (fun i ↦ (S i).isHermitian_adjMatrix_real.eigenvalues₀)
    fun i ↦ ((S i).spectrumMultiset_eq_eigenvalues₀).symm

/-- Factorwise cospectrality is preserved under signed NEPS when `0 ∉ B`. -/
theorem AreCospectral.neps {W : ι → Type*} [∀ i, Fintype (W i)]
    {S₁ : ∀ i, SignedGraph (V i)} {S₂ : ∀ i, SignedGraph (W i)} {B : Finset (ι → Fin 2)}
    (hB0 : (0 : ι → Fin 2) ∉ B) (h : ∀ i, (S₁ i).AreCospectral (S₂ i)) :
    (SignedGraph.neps S₁ B).AreCospectral (SignedGraph.neps S₂ B) := by
  classical
  rw [areCospectral_def, spectrumMultiset_neps_eq_map_eigenvalues₀ S₁ hB0]
  let σ : ∀ i, Fin (Fintype.card (V i)) ≃ Fin (Fintype.card (W i)) :=
    fun i ↦ finCongr (h i).card_eq
  let eig₂ : ∀ i, Fin (Fintype.card (W i)) → ℝ :=
    fun i j ↦ (S₁ i).isHermitian_adjMatrix_real.eigenvalues₀ ((σ i).symm j)
  have heig₂ : ∀ i, Finset.univ.val.map (eig₂ i) = (S₂ i).spectrumMultiset := fun i ↦ by
    rw [map_univ_val_equiv (σ i).symm, (S₁ i).spectrumMultiset_eq_eigenvalues₀.symm,
      (areCospectral_def (S₁ i) (S₂ i)).mp (h i)]
  rw [spectrumMultiset_neps_of_map_eq S₂ hB0 eig₂ heig₂, ← map_univ_val_equiv
    (Equiv.piCongrRight σ) (fun j : (∀ i, Fin (Fintype.card (W i))) ↦
      ∑ β ∈ B, ∏ i : ι, (eig₂ i (j i)) ^ (β i : ℕ))]; congr 1
end FiniteIndex
end NepsSpectrum

/-! ### 4. Signed Cartesian (Box) Product Spectrum and Sanity Witnesses -/

section BoxProdSpectrum
universe u v u₁ u₂

private def uliftSigned {V : Type u} (S : SignedGraph V) : SignedGraph (ULift.{v} V) :=
  ⟨S.ground.comap ULift.down, fun e ↦ S.sign ⟨Sym2.map ULift.down e.val,
    Sym2.ind (fun _ _ h ↦ S.ground.mem_edgeSet.mpr h) e.val e.property⟩⟩

private def uliftSignedIso {V : Type u} (S : SignedGraph V) :
    SignedIso (uliftSigned.{u, v} S) S := ⟨⟨Equiv.ulift, Iff.rfl⟩, fun _ ↦ rfl⟩

private noncomputable def boxProdUliftSignedIso {V₁ : Type u₁} {V₂ : Type u₂}
    (S₁ : SignedGraph V₁) (S₂ : SignedGraph V₂) :
    SignedIso ((uliftSigned.{u₁, u₂} S₁).boxProd (uliftSigned.{u₂, u₁} S₂)) (S₁.boxProd S₂) where
  toIso := ⟨Equiv.ulift.prodCongr Equiv.ulift, fun {x y} ↦ by
    rcases x with ⟨⟨a₁⟩, ⟨b₁⟩⟩; rcases y with ⟨⟨a₂⟩, ⟨b₂⟩⟩
    exact ⟨fun h ↦ h.elim (fun ⟨ha, hb⟩ ↦ .inl ⟨ha, congrArg ULift.up hb⟩)
        (fun ⟨hb, ha⟩ ↦ .inr ⟨hb, congrArg ULift.up ha⟩),
      fun h ↦ h.elim (fun ⟨ha, hb⟩ ↦ .inl ⟨ha, congrArg ULift.down hb⟩)
        (fun ⟨hb, ha⟩ ↦ .inr ⟨hb, congrArg ULift.down ha⟩)⟩⟩
  map_edgeSign' {x y} h := by
    rcases x with ⟨⟨a₁⟩, ⟨b₁⟩⟩; rcases y with ⟨⟨a₂⟩, ⟨b₂⟩⟩; rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · cases hb; exact (edgeSign_boxProd_left S₁ S₂ b₁ ha).trans
        (edgeSign_boxProd_left (uliftSigned.{u₁, u₂} S₁) (uliftSigned.{u₂, u₁} S₂) ⟨b₁⟩ ha).symm
    · cases ha; exact (edgeSign_boxProd_right S₁ S₂ a₁ hb).trans
        (edgeSign_boxProd_right (uliftSigned.{u₁, u₂} S₁) (uliftSigned.{u₂, u₁} S₂) ⟨a₁⟩ hb).symm

private theorem multiset_map_product {α₁ α₂ β₁ β₂ : Type*} (s₁ : Multiset α₁) (s₂ : Multiset α₂)
    (f₁ : α₁ → β₁) (f₂ : α₂ → β₂) :
    (s₁.map f₁) ×ˢ (s₂.map f₂) = (s₁ ×ˢ s₂).map (Prod.map f₁ f₂) := by
  induction s₁ using Multiset.induction_on with
  | empty => simp
  | cons a s₁ ih => simp [Multiset.cons_product, ih, Multiset.map_map, Prod.map]

/-- The real eigenvalue multiset of `S₁.boxProd S₂` consists of all pairwise sums `λ₁ + λ₂`. -/
theorem spectrumMultiset_boxProd {V₁ : Type u₁} {V₂ : Type u₂} (S₁ : SignedGraph V₁)
    (S₂ : SignedGraph V₂) [Fintype V₁] [Fintype V₂] :
    (S₁.boxProd S₂).spectrumMultiset =
      (S₁.spectrumMultiset ×ˢ S₂.spectrumMultiset).map (fun p ↦ p.1 + p.2) := by
  suffices hsame : ∀ {W₁ W₂ : Type (max u₁ u₂)} (T₁ : SignedGraph W₁) (T₂ : SignedGraph W₂)
      [Fintype W₁] [Fintype W₂], (T₁.boxProd T₂).spectrumMultiset =
        (T₁.spectrumMultiset ×ˢ T₂.spectrumMultiset).map (fun p ↦ p.1 + p.2) by
    rw [← (areCospectral_def _ _).mp (boxProdUliftSignedIso S₁ S₂).areCospectral,
      hsame (uliftSigned.{u₁, u₂} S₁) (uliftSigned.{u₂, u₁} S₂),
      (areCospectral_def _ _).mp (uliftSignedIso.{u₁, u₂} S₁).areCospectral,
      (areCospectral_def _ _).mp (uliftSignedIso.{u₂, u₁} S₂).areCospectral]
  intro W₁ W₂ T₁ T₂ hF₁ hF₂; classical
  let instFinPair : ∀ i : Fin 2, Fintype (![W₁, W₂] i) := finTwoFamily hF₁ hF₂
  have h0 : (0 : Fin 2 → Fin 2) ∉ ({![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2)) := by decide
  have hne01 : (![0, 1] : Fin 2 → Fin 2) ≠ ![1, 0] := by decide
  rw [((areCospectral_def _ _).mp (nepsPairBoxSignedIso T₁ T₂).areCospectral).symm,
    @spectrumMultiset_neps_eq_map_eigenvalues (Fin 2) _ _ _ instFinPair _ _ _ h0]
  let e : (∀ i : Fin 2, ![W₁, W₂] i) ≃ W₁ × W₂ :=
    (SimpleGraph.nepsPairBoxIso T₁.ground T₂.ground).toEquiv
  have hsum : (fun w : (∀ i : Fin 2, ![W₁, W₂] i) ↦
      ∑ β ∈ ({![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2)), ∏ i : Fin 2,
        (((finTwoFamily T₁ T₂ i).isHermitian_adjMatrix_real.eigenvalues (w i)) ^
          (β i : ℕ))) = fun w ↦
      (fun p : W₁ × W₂ ↦ T₁.isHermitian_adjMatrix_real.eigenvalues p.1 +
        T₂.isHermitian_adjMatrix_real.eigenvalues p.2) (e w) := by
    funext w; rw [Finset.sum_pair hne01, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
      pow_zero, pow_one, one_mul, mul_one, finTwoFamily_zero, finTwoFamily_one]
    exact add_comm _ _
  rw [hsum, @map_univ_val_equiv (∀ i : Fin 2, ![W₁, W₂] i) (W₁ × W₂) ℝ
    (@Pi.instFintype _ _ _ _ instFinPair) _ e
    (fun p : W₁ × W₂ ↦ T₁.isHermitian_adjMatrix_real.eigenvalues p.1 +
      T₂.isHermitian_adjMatrix_real.eigenvalues p.2)]
  have hspec : ∀ {W : Type (max u₁ u₂)} [Fintype W] [DecidableEq W] (T : SignedGraph W),
      (Finset.univ : Finset W).val.map T.isHermitian_adjMatrix_real.eigenvalues =
        T.spectrumMultiset := fun T ↦ by
    rw [spectrumMultiset_def, T.charpoly_eq_charpoly]
    simpa using T.isHermitian_adjMatrix_real.roots_charpoly_eq_eigenvalues.symm
  rw [← hspec T₁, ← hspec T₂, multiset_map_product, Multiset.map_map]; rfl

theorem charpoly_boxProd {V₁ : Type u₁} {V₂ : Type u₂} (S₁ : SignedGraph V₁)
    (S₂ : SignedGraph V₂) [Fintype V₁] [Fintype V₂] :
    (S₁.boxProd S₂).charpoly = ((S₁.spectrumMultiset ×ˢ S₂.spectrumMultiset).map fun p ↦
      Polynomial.X - Polynomial.C (p.1 + p.2)).prod := by
  rw [(S₁.boxProd S₂).charpoly_eq_prod_spectrumMultiset, spectrumMultiset_boxProd,
    Multiset.map_map]; rfl

theorem AreCospectral.boxProd {V₁ W₁ V₂ W₂ : Type*} [Fintype V₁] [Fintype W₁] [Fintype V₂]
    [Fintype W₂] {S₁ : SignedGraph V₁} {T₁ : SignedGraph W₁} {S₂ : SignedGraph V₂}
    {T₂ : SignedGraph W₂} (h₁ : S₁.AreCospectral T₁) (h₂ : S₂.AreCospectral T₂) :
    (S₁.boxProd S₂).AreCospectral (T₁.boxProd T₂) := by
  rw [areCospectral_def, spectrumMultiset_boxProd, spectrumMultiset_boxProd,
    (areCospectral_def S₁ T₁).mp h₁, (areCospectral_def S₂ T₂).mp h₂]

/-- Symmetric spectrum is preserved under signed Cartesian (box) products. -/
theorem HasSymmetricSpectrum.boxProd {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {S₁ : SignedGraph V₁} {S₂ : SignedGraph V₂} (h₁ : S₁.HasSymmetricSpectrum)
    (h₂ : S₂.HasSymmetricSpectrum) : (S₁.boxProd S₂).HasSymmetricSpectrum := by
  rw [hasSymmetricSpectrum_iff_map_neg, spectrumMultiset_boxProd, Multiset.map_map]
  have hneg : ((fun x : ℝ ↦ -x) ∘ fun p : ℝ × ℝ ↦ p.1 + p.2) =
      ((fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ Prod.map Neg.neg Neg.neg) := by
    funext ⟨a, b⟩; simp [Prod.map, neg_add_rev, add_comm]
  rw [hneg, ← Multiset.map_map, ← multiset_map_product,
    (hasSymmetricSpectrum_iff_map_neg S₁).mp h₁, (hasSymmetricSpectrum_iff_map_neg S₂).mp h₂]

private theorem spectrumMultiset_toAllPos_top_fin_two :
    ((⊤ : SimpleGraph (Fin 2)).toAllPos).spectrumMultiset = {1, -1} := by
  have hchar : ((⊤ : SimpleGraph (Fin 2)).toAllPos).charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (-1)) := by
    rw [charpoly_toAllPos, Matrix.charpoly_fin_two]
    have htr : ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ).trace = 0 := by simp [Matrix.trace]
    have hdet : ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ).det = -1 := by
      rw [Matrix.det_fin_two]; simp
    rw [htr, hdet]; simp only [map_zero, zero_mul, sub_zero, map_neg, map_one]; ring
  rw [spectrumMultiset_def, hchar, Polynomial.roots_mul
    (((Polynomial.monic_X_sub_C (1 : ℝ)).mul (Polynomial.monic_X_sub_C (-1))).ne_zero),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl

theorem spectrumMultiset_boxProd_toAllPos_toAllNeg_top_fin_two :
    (((⊤ : SimpleGraph (Fin 2)).toAllPos).boxProd
        ((⊤ : SimpleGraph (Fin 2)).toAllNeg)).spectrumMultiset = {2, 0, 0, -2} := by
  rw [spectrumMultiset_boxProd, ← (areCospectral_def _ _).mp
    isSwitchingEquiv_toAllPos_toAllNeg_top_fin_two.areCospectral,
    spectrumMultiset_toAllPos_top_fin_two]
  change ((((1 : ℝ) ::ₘ (-1) ::ₘ 0) ×ˢ ((1 : ℝ) ::ₘ (-1) ::ₘ 0)).map fun p ↦ p.1 + p.2) = _
  simp only [Multiset.cons_product, Multiset.zero_product, Multiset.map_cons,
    Multiset.map_zero, Multiset.cons_add, Multiset.zero_add]; norm_num

theorem charpoly_boxProd_toAllPos_toAllNeg_top_fin_two :
    (((⊤ : SimpleGraph (Fin 2)).toAllPos).boxProd ((⊤ : SimpleGraph (Fin 2)).toAllNeg)).charpoly =
      Polynomial.X ^ 4 - 4 * Polynomial.X ^ 2 := by
  rw [charpoly_eq_prod_spectrumMultiset, spectrumMultiset_boxProd_toAllPos_toAllNeg_top_fin_two]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, map_zero, sub_zero, map_neg,
    show Polynomial.C (2 : ℝ) = 2 from map_ofNat Polynomial.C 2]; ring

theorem hasSymmetricSpectrum_boxProd_toAllPos_toAllNeg_top_fin_two :
    (((⊤ : SimpleGraph (Fin 2)).toAllPos).boxProd
        ((⊤ : SimpleGraph (Fin 2)).toAllNeg)).HasSymmetricSpectrum :=
  isSignSymmetric_toAllPos_top_fin_two.hasSymmetricSpectrum.boxProd
    ((isSwitchingEquiv_toAllPos_toAllNeg_top_fin_two.isSwitchingIso.hasSymmetricSpectrum_iff).mp
      isSignSymmetric_toAllPos_top_fin_two.hasSymmetricSpectrum)

private theorem spectrumMultiset_neps_strong_top_fin_two :
    (neps ![(⊤ : SimpleGraph (Fin 2)).toAllPos, (⊤ : SimpleGraph (Fin 2)).toAllPos]
        ({![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → Fin 2))).spectrumMultiset =
      {3, -1, -1, -1} := by
  let eig : ∀ _ : Fin 2, Fin (Fintype.card (Fin 2)) → ℝ := fun _ j ↦ if (j : ℕ) = 0 then 1 else -1
  have hu : (Finset.univ : Finset (Fin (Fintype.card (Fin 2)))).val = {0, 1} := by decide
  have heig : ∀ i : Fin 2, Finset.univ.val.map (eig i) =
      (![(⊤ : SimpleGraph (Fin 2)).toAllPos, (⊤ : SimpleGraph (Fin 2)).toAllPos] i
        ).spectrumMultiset := fun i ↦ by
    fin_cases i <;>
      [change Finset.univ.val.map (eig 0) = ((⊤ : SimpleGraph (Fin 2)).toAllPos).spectrumMultiset;
       change Finset.univ.val.map (eig 1) = ((⊤ : SimpleGraph (Fin 2)).toAllPos).spectrumMultiset]
      <;> (rw [hu, spectrumMultiset_toAllPos_top_fin_two]; simp [eig])
  rw [spectrumMultiset_neps_of_map_eq _ (by decide) eig heig, show
    (Finset.univ : Finset (Fin 2 → Fin (Fintype.card (Fin 2)))).val =
      {![0, 0], ![0, 1], ![1, 0], ![1, 1]} by decide]
  have hne1 : (![0, 1] : Fin 2 → Fin 2) ∉ ({![1, 0], ![1, 1]} : Finset (Fin 2 → Fin 2)) := by
    decide
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Finset.sum_insert hne1,
    Finset.sum_pair (by decide : (![1, 0] : Fin 2 → Fin 2) ≠ ![1, 1]), Fin.prod_univ_two, eig]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Sharpness witness: even when every factor graph is sign-symmetric (`K₂⁺`), including an
even-weight basis vector `![1, 1]` produces a NEPS without symmetric spectrum. -/
theorem not_hasSymmetricSpectrum_neps_strong_top_fin_two :
    ¬(neps ![(⊤ : SimpleGraph (Fin 2)).toAllPos, (⊤ : SimpleGraph (Fin 2)).toAllPos]
        ({![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → Fin 2))).HasSymmetricSpectrum := by
  rw [hasSymmetricSpectrum_def]; intro h
  have h3 := h 3; rw [spectrumMultiset_neps_strong_top_fin_two] at h3
  norm_num [Multiset.count_cons] at h3
end BoxProdSpectrum
end SignedGraph
end SimpleGraph
