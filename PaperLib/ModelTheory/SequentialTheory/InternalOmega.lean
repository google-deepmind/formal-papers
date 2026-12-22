module

public import PaperLib.ModelTheory.SequentialTheory.FirstOrderZFC

import Mathlib.Tactic.FinCases

/-!
# Internal Von Neumann Ordinals and Natural Numbers in Models of $\mathsf{ZFC}$

This module defines the first-order formulas `FirstOrder.SetTheory.isOrdFormula` (transitive and
$\in$-connected sets) and `FirstOrder.SetTheory.isNatFormula` (finite von Neumann ordinals) in
`FirstOrder.Language.setTheory` and develops the theory of $\omega^M$ in any model
`M ⊨ zfcTheory`:

1. **Formula definitions and semantics**: `isOrdFormula`, `isNatFormula`, and their realization
   characterizations `realize_isOrdFormula_iff` and `realize_isNatFormula_iff`.
2. **Closure, strict linear ordering, and predecessors**: `isOrd_empty`, `isNat_empty`,
   `isOrd_of_mem`, `isNat_of_mem`, `isOrd_succ`, `isNat_succ`, `isOrd_mem_trichotomous`,
   `isNat_mem_irrefl`, `isNat_mem_trans`, `isNat_mem_trichotomous`, and `isNat_pred_of_nonempty`.
3. **Existence of $\omega^M$ and definable least-element schema**:
   `exists_omega_set_of_models_zfcTheory` (constructing the internal set collecting all finite
   ordinals) and `isNat_least_of_models_zfcTheory` (for any parameter-rich formula $\psi$).

All theorems are proved using standard Lean axioms.

## References

* Tapani Hyttinen, Jouko Väänänen, *On highly equivalent non-isomorphic countable models of
  arithmetic and set theory*, arXiv:2208.13052 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace FirstOrder.SetTheory

open FirstOrder FirstOrder.Language BoundedFormula ZFC

section Helpers

private lemma fin_snoc_eq_ite {n : ℕ} {α : Type*} (xs : Fin n → α) (a : α) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ ↦ α) xs a i = if h : i.val < n then xs ⟨i.val, h⟩ else a :=
  Fin.lastCases (by simp) (fun j ↦ by simp [Fin.snoc_castSucc, j.isLt]) i

private lemma realize_bvar_M {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (xs : Fin k → M) (i : Fin k) :
    (&i : Language.setTheory.Term (Empty ⊕ Fin k)).realize (Sum.elim Empty.elim xs) = xs i := rfl

private lemma realize_subst1 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 1)
    (t₀ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (setSubstBound φ ![t₀]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs)] :=
  (realize_setSubstBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i; rfl)

private lemma snoc_comp_remove_last2 {M : Type*} {k : ℕ} (p : Fin k → M) (a z : M) :
    (Fin.snoc (Fin.snoc p a) z ∘
      fun i : Fin (k + 1) ↦ if i.val < k then Fin.castSucc i else i.succ) =
      Fin.snoc p z := by
  ext i
  refine Fin.lastCases (by simp) (fun j ↦ by simp [j.isLt]) i

private lemma zfc_mem_no_cycle3 {M : Type*} [Language.setTheory.Structure M] [M ⊨ zfcTheory]
    {a b c : M} (hab : Structure.RelMap Language.setTheory.memSymb ![a, b])
    (hbc : Structure.RelMap Language.setTheory.memSymb ![b, c])
    (hca : Structure.RelMap Language.setTheory.memSymb ![c, a]) : False := by
  obtain ⟨p₁, hp₁⟩ := zfc_upair a b
  obtain ⟨p₂, hp₂⟩ := zfc_upair c c
  obtain ⟨s, hs⟩ := zfc_binUnion p₁ p₂
  have has : Structure.RelMap Language.setTheory.memSymb ![a, s] :=
    (hs a).2 (Or.inl ((hp₁ a).2 (Or.inl rfl)))
  have hbs : Structure.RelMap Language.setTheory.memSymb ![b, s] :=
    (hs b).2 (Or.inl ((hp₁ b).2 (Or.inr rfl)))
  have hcs : Structure.RelMap Language.setTheory.memSymb ![c, s] :=
    (hs c).2 (Or.inr ((hp₂ c).2 (Or.inl rfl)))
  obtain ⟨m, hms, hmin⟩ := zfc_found s ⟨a, has⟩
  rcases (hs m).1 hms with hm1 | hm2
  · rcases (hp₁ m).1 hm1 with rfl | rfl
    · exact hmin c hca hcs
    · exact hmin a hab has
  · rcases (hp₂ m).1 hm2 with rfl | rfl
    · exact hmin b hbc hbs
    · exact hmin b hbc hbs

end Helpers

/-! ### 1. First-Order Formulas for Ordinals and Finite Ordinals -/

/-- First-order $\mathcal{L}_\in$-formula `isOrdFormula` with 1 free variable expressing that
`v_0` is a von Neumann ordinal (transitive and $\in$-connected). -/
def isOrdFormula : Language.setTheory.BoundedFormula Empty 1 :=
  setBdAllMem (&0) (setBdAllMem (&1) (setMemFormula (&2) (&0))) ⊓
  setBdAllMem (&0) (setBdAllMem (&0)
    ((setMemFormula (&1) (&2)) ⊔ (&1 =' &2) ⊔ (setMemFormula (&2) (&1))))

theorem isOrdFormula_def : isOrdFormula =
    setBdAllMem (&0) (setBdAllMem (&1) (setMemFormula (&2) (&0))) ⊓
    setBdAllMem (&0) (setBdAllMem (&0)
      ((setMemFormula (&1) (&2)) ⊔ (&1 =' &2) ⊔ (setMemFormula (&2) (&1)))) := by rfl

/-- Realization characterization of `isOrdFormula`. -/
@[simp, grind =] theorem realize_isOrdFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (x : M) :
    isOrdFormula.Realize Empty.elim ![x] ↔
      (∀ u w : M, Structure.RelMap Language.setTheory.memSymb ![u, x] →
        Structure.RelMap Language.setTheory.memSymb ![w, u] →
        Structure.RelMap Language.setTheory.memSymb ![w, x]) ∧
      (∀ u v : M, Structure.RelMap Language.setTheory.memSymb ![u, x] →
        Structure.RelMap Language.setTheory.memSymb ![v, x] →
        Structure.RelMap Language.setTheory.memSymb ![u, v] ∨ u = v ∨
          Structure.RelMap Language.setTheory.memSymb ![v, u]) := by
  rw [isOrdFormula_def]
  simp only [BoundedFormula.realize_inf, realize_setBdAllMem, realize_setMemFormula,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_bvar_M,
    fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod, Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT,
    dite_true, dite_false, Matrix.cons_val_fin_one, or_assoc]
  exact and_congr
    (forall_congr' fun _ ↦ ⟨fun h _ h1 h2 ↦ h h1 _ h2, fun h h1 _ h2 ↦ h _ h1 h2⟩)
    (forall_congr' fun _ ↦ ⟨fun h _ h1 h2 ↦ h h1 _ h2, fun h h1 _ h2 ↦ h _ h1 h2⟩)

/-- First-order $\mathcal{L}_\in$-formula `isNatFormula` with 1 free variable expressing that
`v_0` is a finite von Neumann ordinal (an ordinal such that `v_0` and all `z ∈ v_0` are empty or
a successor). -/
def isNatFormula : Language.setTheory.BoundedFormula Empty 1 :=
  isOrdFormula ⊓
  (setBdAllMem (&0) ⊥ ⊔
    ∃' ∀' (setMemFormula (&2) (&0) ⇔ (setMemFormula (&2) (&1) ⊔ (&2 =' &1)))) ⊓
  setBdAllMem (&0) (setBdAllMem (&1) ⊥ ⊔
    ∃' ∀' (setMemFormula (&3) (&1) ⇔ (setMemFormula (&3) (&2) ⊔ (&3 =' &2))))

theorem isNatFormula_def : isNatFormula =
    isOrdFormula ⊓
    (setBdAllMem (&0) ⊥ ⊔
      ∃' ∀' (setMemFormula (&2) (&0) ⇔ (setMemFormula (&2) (&1) ⊔ (&2 =' &1)))) ⊓
    setBdAllMem (&0) (setBdAllMem (&1) ⊥ ⊔
      ∃' ∀' (setMemFormula (&3) (&1) ⇔ (setMemFormula (&3) (&2) ⊔ (&3 =' &2)))) := by rfl

/-- Realization characterization of `isNatFormula`. -/
@[simp, grind =] theorem realize_isNatFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (x : M) :
    isNatFormula.Realize Empty.elim ![x] ↔
      isOrdFormula.Realize Empty.elim ![x] ∧
      ((∀ w : M, ¬ Structure.RelMap Language.setTheory.memSymb ![w, x]) ∨
        ∃ u : M, ∀ w : M, Structure.RelMap Language.setTheory.memSymb ![w, x] ↔
          Structure.RelMap Language.setTheory.memSymb ![w, u] ∨ w = u) ∧
      (∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, x] →
        (∀ w : M, ¬ Structure.RelMap Language.setTheory.memSymb ![w, z]) ∨
          ∃ u : M, ∀ w : M, Structure.RelMap Language.setTheory.memSymb ![w, z] ↔
            Structure.RelMap Language.setTheory.memSymb ![w, u] ∨ w = u) := by
  rw [isNatFormula_def]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_sup, realize_setBdAllMem,
    BoundedFormula.realize_bot, imp_false, BoundedFormula.realize_ex, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, realize_setMemFormula, BoundedFormula.realize_bdEqual,
    realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod, Nat.succ_eq_add_one, Nat.reduceAdd,
    Nat.reduceMod, Nat.reduceLT, dite_true, dite_false, Matrix.cons_val_fin_one, and_assoc]

/-! ### 2. Closure, Ordering, Predecessor, and Least-Element Properties of $\omega^M$ -/

section ModelsZFC

variable {M : Type*} [Language.setTheory.Structure M]

/-- An empty set in a structure satisfies `isOrdFormula`. -/
theorem isOrd_empty {e : M} (he : ∀ z : M, ¬ Structure.RelMap Language.setTheory.memSymb ![z, e]) :
    isOrdFormula.Realize Empty.elim ![e] :=
  (realize_isOrdFormula_iff e).2 ⟨fun u _ hu ↦ (he u hu).elim, fun u _ hu ↦ (he u hu).elim⟩

/-- An empty set in a structure satisfies `isNatFormula`. -/
theorem isNat_empty {e : M} (he : ∀ z : M, ¬ Structure.RelMap Language.setTheory.memSymb ![z, e]) :
    isNatFormula.Realize Empty.elim ![e] :=
  (realize_isNatFormula_iff e).2 ⟨isOrd_empty he, Or.inl he, fun z hz ↦ (he z hz).elim⟩

/-- Successor preserves `isOrdFormula` in any structure. -/
theorem isOrd_succ {x s : M} (hx : isOrdFormula.Realize Empty.elim ![x])
    (hs : ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, s] ↔
      Structure.RelMap Language.setTheory.memSymb ![z, x] ∨ z = x) :
    isOrdFormula.Realize Empty.elim ![s] := by
  obtain ⟨htrans, hconn⟩ := (realize_isOrdFormula_iff x).1 hx
  refine (realize_isOrdFormula_iff s).2 ⟨fun u w hus hwu ↦ ?_, fun u v hus hvs ↦ ?_⟩
  · rcases (hs u).1 hus with hux | rfl
    · exact (hs w).2 (Or.inl (htrans u w hux hwu))
    · exact (hs w).2 (Or.inl hwu)
  · rcases (hs u).1 hus with hux | rfl <;> rcases (hs v).1 hvs with hvx | rfl
    · exact hconn u v hux hvx
    · exact Or.inl hux
    · exact Or.inr (Or.inr hvx)
    · exact Or.inr (Or.inl rfl)

/-- Successor preserves `isNatFormula` in any structure. -/
theorem isNat_succ {x s : M} (hx : isNatFormula.Realize Empty.elim ![x])
    (hs : ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, s] ↔
      Structure.RelMap Language.setTheory.memSymb ![z, x] ∨ z = x) :
    isNatFormula.Realize Empty.elim ![s] := by
  obtain ⟨hxOrd, hxZS, hxMem⟩ := (realize_isNatFormula_iff x).1 hx
  refine (realize_isNatFormula_iff s).2 ⟨isOrd_succ hxOrd hs, Or.inr ⟨x, hs⟩, fun z hzs ↦ ?_⟩
  rcases (hs z).1 hzs with hzx | rfl
  · exact hxMem z hzx
  · exact hxZS

/-- Transitivity of `∈` into a finite ordinal in any structure. -/
theorem isNat_mem_trans {x y z : M} (hz : isNatFormula.Realize Empty.elim ![z])
    (hxy : Structure.RelMap Language.setTheory.memSymb ![x, y])
    (hyz : Structure.RelMap Language.setTheory.memSymb ![y, z]) :
    Structure.RelMap Language.setTheory.memSymb ![x, z] :=
  ((realize_isOrdFormula_iff z).1 ((realize_isNatFormula_iff z).1 hz).1).1 y x hyz hxy

variable [M ⊨ zfcTheory]

/-- Every element of an ordinal in `M ⊨ zfcTheory` is an ordinal. -/
theorem isOrd_of_mem {x y : M} (hx : isOrdFormula.Realize Empty.elim ![x])
    (hyx : Structure.RelMap Language.setTheory.memSymb ![y, x]) :
    isOrdFormula.Realize Empty.elim ![y] := by
  obtain ⟨htrans, hconn⟩ := (realize_isOrdFormula_iff x).1 hx
  refine (realize_isOrdFormula_iff y).2 ⟨fun u w huy hwu ↦ ?_, fun u v huy hvy ↦ ?_⟩
  · have hux : Structure.RelMap Language.setTheory.memSymb ![u, x] := htrans y u hyx huy
    have hwx : Structure.RelMap Language.setTheory.memSymb ![w, x] := htrans u w hux hwu
    rcases hconn w y hwx hyx with hwy | rfl | hyw
    · exact hwy
    · exact (zfc_mem_asym huy hwu).elim
    · exact (zfc_mem_no_cycle3 huy hyw hwu).elim
  · exact hconn u v (htrans y u hyx huy) (htrans y v hyx hvy)

/-- Every element of a finite ordinal in `M ⊨ zfcTheory` is a finite ordinal. -/
theorem isNat_of_mem {x y : M} (hx : isNatFormula.Realize Empty.elim ![x])
    (hyx : Structure.RelMap Language.setTheory.memSymb ![y, x]) :
    isNatFormula.Realize Empty.elim ![y] := by
  obtain ⟨hxOrd, _, hxmem⟩ := (realize_isNatFormula_iff x).1 hx
  have htrans := ((realize_isOrdFormula_iff x).1 hxOrd).1
  exact (realize_isNatFormula_iff y).2
    ⟨isOrd_of_mem hxOrd hyx, hxmem y hyx, fun z hzy ↦ hxmem z (htrans y z hyx hzy)⟩

private lemma isOrd_sdiff_empty_imp_subset {x y : M}
    (hx : isOrdFormula.Realize Empty.elim ![x]) (hy : isOrdFormula.Realize Empty.elim ![y])
    (hne : ∃ z : M, Structure.RelMap Language.setTheory.memSymb ![z, x] ∧
      ¬ Structure.RelMap Language.setTheory.memSymb ![z, y]) :
    Structure.RelMap Language.setTheory.memSymb ![y, x] := by
  let ψ : Language.setTheory.BoundedFormula Empty 3 := ∼(setMemFormula (&2) (&0))
  obtain ⟨d, hd⟩ := zfc_sep ψ ![y] x
  have hd_iff : ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, d] ↔
      Structure.RelMap Language.setTheory.memSymb ![z, x] ∧
        ¬ Structure.RelMap Language.setTheory.memSymb ![z, y] := fun z ↦ by
    refine (hd z).trans (and_congr Iff.rfl ?_)
    simp only [ψ, BoundedFormula.realize_not, realize_setMemFormula, realize_bvar_M,
      fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod, Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT,
      dite_true, dite_false, Matrix.cons_val_fin_one]
  obtain ⟨z₀, hz₀x, hz₀y⟩ := hne
  obtain ⟨α, hαd, hαmin⟩ := zfc_found d ⟨z₀, (hd_iff z₀).2 ⟨hz₀x, hz₀y⟩⟩
  obtain ⟨hαx, hαy⟩ := (hd_iff α).1 hαd
  have hαOrd := isOrd_of_mem hx hαx
  have hα_sub_y : ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, α] →
      Structure.RelMap Language.setTheory.memSymb ![z, y] := fun z hzα ↦ by
    by_contra hzy
    have hzx := ((realize_isOrdFormula_iff x).1 hx).1 α z hαx hzα
    exact hαmin z hzα ((hd_iff z).2 ⟨hzx, hzy⟩)
  have hy_sub_α : ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, y] →
      Structure.RelMap Language.setTheory.memSymb ![z, α] := by
    by_contra hnot
    push Not at hnot
    obtain ⟨d', hd'⟩ := zfc_sep ψ ![α] y
    have hd'_iff : ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, d'] ↔
        Structure.RelMap Language.setTheory.memSymb ![z, y] ∧
          ¬ Structure.RelMap Language.setTheory.memSymb ![z, α] := fun z ↦ by
      refine (hd' z).trans (and_congr Iff.rfl ?_)
      simp only [ψ, BoundedFormula.realize_not, realize_setMemFormula, realize_bvar_M,
        fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod, Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT,
        dite_true, dite_false, Matrix.cons_val_fin_one]
    obtain ⟨w₀, hw₀y, hw₀α⟩ := hnot
    obtain ⟨β, hβd', hβmin⟩ := zfc_found d' ⟨w₀, (hd'_iff w₀).2 ⟨hw₀y, hw₀α⟩⟩
    obtain ⟨hβy, hβα⟩ := (hd'_iff β).1 hβd'
    have hβ_sub_α : ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, β] →
        Structure.RelMap Language.setTheory.memSymb ![z, α] := fun z hzβ ↦ by
      by_contra hzα
      have hzy := ((realize_isOrdFormula_iff y).1 hy).1 β z hβy hzβ
      exact hβmin z hzβ ((hd'_iff z).2 ⟨hzy, hzα⟩)
    have hα_sub_β : ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, α] →
        Structure.RelMap Language.setTheory.memSymb ![z, β] := fun z hzα ↦ by
      rcases ((realize_isOrdFormula_iff y).1 hy).2 z β (hα_sub_y z hzα) hβy with hzβ | rfl | hβz
      · exact hzβ
      · exact (hβα hzα).elim
      · exact (hβα (((realize_isOrdFormula_iff α).1 hαOrd).1 z β hzα hβz)).elim
    have hαβ : α = β := zfc_ext fun z ↦ ⟨hα_sub_β z, hβ_sub_α z⟩
    exact hαy (hαβ ▸ hβy)
  have hαy_eq : α = y := zfc_ext fun z ↦ ⟨hα_sub_y z, hy_sub_α z⟩
  exact hαy_eq ▸ hαx

/-- Trichotomy of `∈` on ordinals in any model `M ⊨ zfcTheory`. -/
theorem isOrd_mem_trichotomous {x y : M} (hx : isOrdFormula.Realize Empty.elim ![x])
    (hy : isOrdFormula.Realize Empty.elim ![y]) :
    Structure.RelMap Language.setTheory.memSymb ![x, y] ∨ x = y ∨
      Structure.RelMap Language.setTheory.memSymb ![y, x] := by
  by_cases hxy : ∃ z : M, Structure.RelMap Language.setTheory.memSymb ![z, x] ∧
      ¬ Structure.RelMap Language.setTheory.memSymb ![z, y]
  · exact Or.inr (Or.inr (isOrd_sdiff_empty_imp_subset hx hy hxy))
  · by_cases hyx : ∃ z : M, Structure.RelMap Language.setTheory.memSymb ![z, y] ∧
        ¬ Structure.RelMap Language.setTheory.memSymb ![z, x]
    · exact Or.inl (isOrd_sdiff_empty_imp_subset hy hx hyx)
    · push Not at hxy hyx
      exact Or.inr (Or.inl (zfc_ext fun z ↦ ⟨hxy z, hyx z⟩))

/-- Irreflexivity of `∈` on finite ordinals in `M ⊨ zfcTheory`. -/
theorem isNat_mem_irrefl {x : M} (_ : isNatFormula.Realize Empty.elim ![x]) :
    ¬ Structure.RelMap Language.setTheory.memSymb ![x, x] := zfc_mem_irrefl x

/-- Trichotomy of `∈` on finite ordinals in `M ⊨ zfcTheory`. -/
theorem isNat_mem_trichotomous {x y : M} (hx : isNatFormula.Realize Empty.elim ![x])
    (hy : isNatFormula.Realize Empty.elim ![y]) :
    Structure.RelMap Language.setTheory.memSymb ![x, y] ∨ x = y ∨
      Structure.RelMap Language.setTheory.memSymb ![y, x] :=
  isOrd_mem_trichotomous ((realize_isNatFormula_iff x).1 hx).1
    ((realize_isNatFormula_iff y).1 hy).1

/-- Existence of the internal set `ω^M` collecting all finite ordinals in `M ⊨ zfcTheory`. -/
theorem exists_omega_set_of_models_zfcTheory :
    ∃ ω_set : M, ∀ x : M, Structure.RelMap Language.setTheory.memSymb ![x, ω_set] ↔
      isNatFormula.Realize Empty.elim ![x] := by
  obtain ⟨I, ⟨e, heI, heEmpty⟩, hIstep⟩ := (realize_zfcInfinity_iff M).1
    (Theory.realize_sentence_of_mem zfcTheory zfcInfinity_mem_zfcTheory)
  let φNat : Language.setTheory.BoundedFormula Empty 2 :=
    setSubstBound isNatFormula ![&1]
  obtain ⟨ω_set, hω_sep⟩ := zfc_sep φNat Fin.elim0 I
  have hω_iff : ∀ x : M, Structure.RelMap Language.setTheory.memSymb ![x, ω_set] ↔
      Structure.RelMap Language.setTheory.memSymb ![x, I] ∧
        isNatFormula.Realize Empty.elim ![x] := fun x ↦ by
    refine (hω_sep x).trans (and_congr Iff.rfl ?_)
    simp only [φNat, realize_subst1, realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod,
      Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_false]
  refine ⟨ω_set, fun x ↦ ⟨fun hx ↦ (hω_iff x).1 hx |>.2, fun hxNat ↦ ?_⟩⟩
  refine (hω_iff x).2 ⟨?_, hxNat⟩
  by_contra hxI
  obtain ⟨sx, hsx⟩ := zfc_succ x
  let φBad : Language.setTheory.BoundedFormula Empty 3 :=
    setSubstBound isNatFormula ![&2] ⊓ ∼(setMemFormula (&2) (&0))
  obtain ⟨B, hB⟩ := zfc_sep φBad ![I] sx
  have hB_iff : ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, B] ↔
      Structure.RelMap Language.setTheory.memSymb ![z, sx] ∧
        isNatFormula.Realize Empty.elim ![z] ∧
        ¬ Structure.RelMap Language.setTheory.memSymb ![z, I] := fun z ↦ by
    refine (hB z).trans (and_congr Iff.rfl ?_)
    simp only [φBad, BoundedFormula.realize_inf, realize_subst1, BoundedFormula.realize_not,
      realize_setMemFormula, realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod,
      Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_true, dite_false,
      Matrix.cons_val_fin_one]
  have hxB : Structure.RelMap Language.setTheory.memSymb ![x, B] :=
    (hB_iff x).2 ⟨(hsx x).2 (Or.inr rfl), hxNat, hxI⟩
  obtain ⟨m, hmB, hmMin⟩ := zfc_found B ⟨x, hxB⟩
  obtain ⟨hmsx, hmNat, hmI⟩ := (hB_iff m).1 hmB
  rcases ((realize_isNatFormula_iff m).1 hmNat).2.1 with hmEmpty | ⟨u, hu⟩
  · have hme : m = e := zfc_ext fun z ↦
      ⟨fun hz ↦ (hmEmpty z hz).elim, fun hz ↦ (heEmpty z hz).elim⟩
    exact hmI (hme ▸ heI)
  · have hum : Structure.RelMap Language.setTheory.memSymb ![u, m] := (hu u).2 (Or.inr rfl)
    have husx : Structure.RelMap Language.setTheory.memSymb ![u, sx] :=
      ((realize_isOrdFormula_iff sx).1
        (isOrd_succ ((realize_isNatFormula_iff x).1 hxNat).1 hsx)).1 m u hmsx hum
    have huNat : isNatFormula.Realize Empty.elim ![u] := isNat_of_mem hmNat hum
    have huI : Structure.RelMap Language.setTheory.memSymb ![u, I] := by
      by_contra huNotI
      exact hmMin u hum ((hB_iff u).2 ⟨husx, huNat, huNotI⟩)
    obtain ⟨s, hsI, hs⟩ := hIstep u huI
    have hms : m = s := zfc_ext fun z ↦ (hu z).trans (hs z).symm
    exact hmI (hms ▸ hsI)

/-- Every nonempty finite ordinal in `M ⊨ zfcTheory` has an immediate `∈`-predecessor in `ω^M`. -/
theorem isNat_pred_of_nonempty {x : M} (hx : isNatFormula.Realize Empty.elim ![x])
    (hne : ∃ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x]) :
    ∃ u : M, isNatFormula.Realize Empty.elim ![u] ∧
      ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, x] ↔
        Structure.RelMap Language.setTheory.memSymb ![z, u] ∨ z = u := by
  obtain ⟨y, hyx⟩ := hne
  rcases ((realize_isNatFormula_iff x).1 hx).2.1 with hEmpty | ⟨u, hu⟩
  · exact (hEmpty y hyx).elim
  · exact ⟨u, isNat_of_mem hx ((hu u).2 (Or.inr rfl)), hu⟩

/-- **Definable least-element schema on `ω^M`**: for any `k : ℕ`, any formula
`ψ : Language.setTheory.BoundedFormula Empty (k + 1)`, and any parameter tuple `p : Fin k → M`,
if some `x` satisfies `isNatFormula` and `ψ(p, x)`, there exists an `∈`-least `x₀` satisfying both
`isNatFormula` and `ψ(p, x₀)`. -/
theorem isNat_least_of_models_zfcTheory {k : ℕ}
    (ψ : Language.setTheory.BoundedFormula Empty (k + 1)) (p : Fin k → M)
    (hex : ∃ x : M, isNatFormula.Realize Empty.elim ![x] ∧ ψ.Realize Empty.elim (Fin.snoc p x)) :
    ∃ x₀ : M, isNatFormula.Realize Empty.elim ![x₀] ∧
      ψ.Realize Empty.elim (Fin.snoc p x₀) ∧
      ∀ y : M, isNatFormula.Realize Empty.elim ![y] →
        ψ.Realize Empty.elim (Fin.snoc p y) →
        x₀ = y ∨ Structure.RelMap Language.setTheory.memSymb ![x₀, y] := by
  obtain ⟨ω_set, hω⟩ := exists_omega_set_of_models_zfcTheory (M := M)
  obtain ⟨S, hS⟩ := zfc_sep (ψ.liftAt 1 k) p ω_set
  have hS_iff : ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, S] ↔
      isNatFormula.Realize Empty.elim ![z] ∧ ψ.Realize Empty.elim (Fin.snoc p z) := fun z ↦ by
    refine (hS z).trans (and_congr (hω z) ?_)
    rw [realize_liftAt_one (Nat.le_succ k), snoc_comp_remove_last2]
  obtain ⟨x, hxNat, hxψ⟩ := hex
  obtain ⟨x₀, hx₀S, hx₀min⟩ := zfc_found S ⟨x, (hS_iff x).2 ⟨hxNat, hxψ⟩⟩
  obtain ⟨hx₀Nat, hx₀ψ⟩ := (hS_iff x₀).1 hx₀S
  refine ⟨x₀, hx₀Nat, hx₀ψ, fun y hyNat hyψ ↦ ?_⟩
  rcases isNat_mem_trichotomous hx₀Nat hyNat with hlt | rfl | hgt
  · exact Or.inr hlt
  · exact Or.inl rfl
  · exact (hx₀min y hgt ((hS_iff y).2 ⟨hyNat, hyψ⟩)).elim

end ModelsZFC

end FirstOrder.SetTheory
