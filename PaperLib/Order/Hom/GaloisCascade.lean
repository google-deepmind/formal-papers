module

public import PaperLib.Order.Hom.RightKan
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.Hom.WithTopBot
public import Mathlib.Order.UpperLower.Closure

import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.FinCases

/-!
# Fiber-Cascade Representations and Lower Galois Cascades

This module develops two structural decompositions for finite-chain valued order extensions
(`Fin (D + 1)`) on an arbitrary preorder `P`:

1. **Fiber-cascade representation of `OrderHom.preorderRightKan`**:
   For `A : Set P` and `F : A → Fin (D + 1)`, `OrderHom.preorderRightKan A F p ≤ d.castSucc` holds
   if and only if `∃ a : A, p ≤ a.1 ∧ F a ≤ d.castSucc`, yielding an explicit cascade
   characterization of the level fibers `preorderRightKan A F p = d.castSucc` and
   `preorderRightKan A F p = Fin.last D` in terms of `lowerClosure` of the fibers of `F`. For any
   finite set `S : Set P`, `LowerSet.coe_lowerClosure_eq_maximals_of_finite` reduces
   `lowerClosure S` to `lowerClosure {x | Maximal (· ∈ S) x}`, yielding the maximal-element fiber
   cascade when `A` is finite.
2. **Lower Galois cascades (`OrderHom.galoisCascade`)**:
   Given a monotone family `g : Fin D →o P`, `OrderHom.galoisCascade g : P →o Fin (D + 1)` sends
   `p : P` to the least `d : Fin D` with `p ≤ g d` (via `d.castSucc`), or `Fin.last D` if none.
   While no untopped `GaloisConnection` between `P` and `Fin (D + 1)` can exist when `P` has no
   greatest element (`OrderHom.not_exists_galoisConnection_finSucc_of_noTop`), adjoining a top
   element via `OrderHom.withTopGaloisCascade g` and `OrderHom.withTopLiftCascade g` produces a
   genuine `GaloisConnection` (`OrderHom.galoisConnection_galoisCascade`).
3. **Cautious approximation theorem**:
   For `F : A → Fin (D + 1)` and monotone `g : Fin D →o P`,
   `(∀ a : A, galoisCascade g a.1 ≤ F a) ↔ ∀ (a : A) (d : Fin D), F a ≤ d.castSucc → a.1 ≤ g d`.
   Whenever `g d` is a least upper bound of `{x : P | ∃ hx : x ∈ A, F ⟨x, hx⟩ ≤ d.castSucc}` for
   every `d : Fin D`, `g` is automatically monotone, `galoisCascade` is a global lower
   approximation `∀ p : P, galoisCascade g p ≤ preorderRightKan A F p`, and `g` is pointwise least
   among all monotone `g'` satisfying `∀ a : A, galoisCascade g' a.1 ≤ F a`.
4. **Separation witnesses on `ℕ × ℕ`**:
   Explicit non-vacuity and sharpness witnesses showing failure of untopped Galois connections on
   `ℕ × ℕ`, failure of monotonicity and cautious approximation for exact-fiber LUBs, and a strict
   inequality `galoisCascade g p < preorderRightKan A F p` for downward-closed level-set LUBs.

## Main declarations

- `OrderHom.preorderRightKan_le_castSucc_iff_exists`,
  `OrderHom.preorderRightKan_eq_castSucc_iff`, `OrderHom.preorderRightKan_eq_last_iff`,
  `LowerSet.lowerClosure_maximals_eq_of_finite`, `LowerSet.coe_lowerClosure_eq_maximals_of_finite`,
  `OrderHom.preorderRightKan_eq_castSucc_iff_maximals`,
  `OrderHom.preorderRightKan_eq_last_iff_maximals`.
- `OrderHom.galoisCascade`, `OrderHom.galoisCascade_def`, `OrderHom.galoisCascade_apply`,
  `OrderHom.galoisCascade_le_castSucc_iff`, `OrderHom.galoisCascade_eq_castSucc_iff`,
  `OrderHom.galoisCascade_eq_last_iff`.
- `OrderHom.withTopLiftCascade`, `OrderHom.withTopLiftCascade_def`,
  `OrderHom.withTopLiftCascade_castSucc`, `OrderHom.withTopLiftCascade_last`,
  `OrderHom.withTopGaloisCascade`, `OrderHom.withTopGaloisCascade_coe`,
  `OrderHom.withTopGaloisCascade_top`, `OrderHom.withTopGaloisCascade_eq_galoisCascade_comp`,
  `OrderHom.galoisCascade_le_iff_coe_le_withTopLiftCascade`,
  `OrderHom.galoisConnection_galoisCascade`, `OrderHom.galoisConnection_galoisCascade_comp`,
  `OrderHom.not_exists_galoisConnection_finSucc_of_noTop`.
- `OrderHom.forall_galoisCascade_le_iff`, `OrderHom.monotone_of_forall_isLUB_le_castSucc`,
  `OrderHom.galoisCascade_le_preorderRightKan_of_isLUB`, `OrderHom.le_of_isLUB_of_galoisCascade_le`,
  `OrderHom.cautious_approximation_of_isLUB`.
- `OrderHom.prodNatCascadeSupport`, `OrderHom.prodNatStaircase`, `OrderHom.prodNatFiberLub`,
  `OrderHom.prodNatPrefixLub`, `OrderHom.prodNat_not_exists_galoisConnection`,
  `OrderHom.prodNatFiberLub_isLUB`, `OrderHom.not_monotone_prodNatFiberLub`,
  `OrderHom.prodNatFiberLub_not_approx`, `OrderHom.prodNatPrefixLub_isLUB`,
  `OrderHom.galoisCascade_prodNatPrefixLub_lt_preorderRightKan`,
  `OrderHom.galoisCascade_prodNatPrefixLub_eq_last`.

## References

* David C. Norris, *Dose-Escalation Trial Protocols that Extend Naturally to Admit Titration*,
  arXiv:2507.01370 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LowerSet

section FiniteLowerClosure

/-- The downward closure of a finite subset `S` of a preorder equals the downward closure of
its maximal elements `{x | Maximal (· ∈ S) x}` as a `LowerSet`. -/
theorem lowerClosure_maximals_eq_of_finite {P : Type*} [Preorder P] {S : Set P}
    (hS : S.Finite) :
    lowerClosure {x | Maximal (· ∈ S) x} = lowerClosure S := by
  refine le_antisymm (lowerClosure_mono (setOfPred_maximal_subset S)) ?_
  rw [lowerClosure_le]
  intro x hx
  obtain ⟨m, hxm, hm⟩ := hS.exists_le_maximal hx
  exact ⟨m, hm, hxm⟩

/-- As subsets of a preorder `P`, `(lowerClosure S : Set P)` equals
`(lowerClosure {x | Maximal (· ∈ S) x} : Set P)` for every finite `S : Set P`. -/
theorem coe_lowerClosure_eq_maximals_of_finite {P : Type*} [Preorder P] {S : Set P}
    (hS : S.Finite) :
    (lowerClosure S : Set P) = (lowerClosure {x | Maximal (· ∈ S) x} : Set P) :=
  congrArg SetLike.coe (lowerClosure_maximals_eq_of_finite hS).symm

end FiniteLowerClosure

end LowerSet

namespace OrderHom

section FiberCascade

variable {P : Type*} [Preorder P] {D : ℕ}

private lemma le_castSucc_iff_lt_succ {x : Fin (D + 1)} {d : Fin D} :
    x ≤ d.castSucc ↔ x < d.succ := by
  simp only [Fin.le_iff_val_le_val, Fin.lt_def, Fin.val_castSucc, Fin.val_succ,
    Nat.lt_succ_iff]

private lemma mem_lowerClosure_fiber_iff (A : Set P) (F : A → Fin (D + 1)) (p : P)
    (d : Fin D) :
    p ∈ (lowerClosure (_root_.Subtype.val '' (F ⁻¹' {d.castSucc})) : Set P) ↔
      ∃ a : A, F a = d.castSucc ∧ p ≤ a.val := by
  simp only [SetLike.mem_coe, mem_lowerClosure, Set.mem_image, Set.mem_preimage,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, ⟨a, haF, rfl⟩, hpx⟩
    exact ⟨a, haF, hpx⟩
  · rintro ⟨a, haF, hpa⟩
    exact ⟨a.val, ⟨a, haF, rfl⟩, hpa⟩

/-- A `Fin (D + 1)`-valued preorder right Kan extension satisfies `preorderRightKan A F p ≤
d.castSucc` (`d : Fin D`) if and only if some `a : A` above `p` has `F a ≤ d.castSucc`. -/
theorem preorderRightKan_le_castSucc_iff_exists (A : Set P) (F : A → Fin (D + 1)) (p : P)
    (d : Fin D) :
    preorderRightKan A F p ≤ d.castSucc ↔ ∃ a : A, p ≤ a.val ∧ F a ≤ d.castSucc := by
  rw [preorderRightKan_apply, le_castSucc_iff_lt_succ, iInf_lt_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a.val, a.property, le_castSucc_iff_lt_succ.mpr ha⟩
  · rintro ⟨a, hpa, hFa⟩
    exact ⟨⟨a, hpa⟩, le_castSucc_iff_lt_succ.mp hFa⟩

/-- Fiber-cascade characterization of `OrderHom.preorderRightKan A F p = d.castSucc`: `p` lies in
the downward closure of the `d.castSucc`-fiber of `F` and in no lower fiber's downward closure. -/
theorem preorderRightKan_eq_castSucc_iff (A : Set P) (F : A → Fin (D + 1)) (p : P)
    (d : Fin D) :
    preorderRightKan A F p = d.castSucc ↔
      p ∈ (lowerClosure (_root_.Subtype.val '' (F ⁻¹' {d.castSucc})) : Set P) ∧
        ∀ j : Fin D, j < d →
          p ∉ (lowerClosure (_root_.Subtype.val '' (F ⁻¹' {j.castSucc})) : Set P) := by
  constructor
  · intro hp
    refine ⟨?_, fun j hj hmem ↦ ?_⟩
    · have hle : preorderRightKan A F p ≤ d.castSucc := hp.le
      obtain ⟨a, hpa, hFa⟩ := (preorderRightKan_le_castSucc_iff_exists A F p d).mp hle
      have ha_eq : F a = d.castSucc :=
        le_antisymm hFa (hp ▸ preorderRightKan_le_of_le A F hpa)
      exact (mem_lowerClosure_fiber_iff A F p d).mpr ⟨a, ha_eq, hpa⟩
    · obtain ⟨a, haF, hpa⟩ := (mem_lowerClosure_fiber_iff A F p j).mp hmem
      have hle : d.castSucc ≤ j.castSucc := by
        simpa [hp, haF] using preorderRightKan_le_of_le A F hpa
      exact absurd hle (not_le_of_gt (Fin.castSucc_lt_castSucc_iff.mpr hj))
  · rintro ⟨hd, hprev⟩
    obtain ⟨a, haF, hpa⟩ := (mem_lowerClosure_fiber_iff A F p d).mp hd
    refine le_antisymm ?_ ?_
    · simpa [haF] using preorderRightKan_le_of_le A F hpa
    · rw [le_preorderRightKan_iff]
      intro b hpb
      by_contra hlt
      have hlt' : F b < d.castSucc := lt_of_not_ge hlt
      have hb_lt_D : (F b).val < D := lt_trans hlt' d.isLt
      let j : Fin D := ⟨(F b).val, hb_lt_D⟩
      have hj_lt : j < d := hlt'
      have hj_eq : F b = j.castSucc := Fin.ext rfl
      exact hprev j hj_lt ((mem_lowerClosure_fiber_iff A F p j).mpr ⟨b, hj_eq, hpb⟩)

/-- `OrderHom.preorderRightKan A F p = Fin.last D` if and only if `p` avoids the downward closure
of every non-top fiber `d.castSucc` (`d : Fin D`). -/
theorem preorderRightKan_eq_last_iff (A : Set P) (F : A → Fin (D + 1)) (p : P) :
    preorderRightKan A F p = Fin.last D ↔
      ∀ j : Fin D, p ∉ (lowerClosure (_root_.Subtype.val '' (F ⁻¹' {j.castSucc})) : Set P) := by
  constructor
  · intro hp j hmem
    obtain ⟨a, haF, hpa⟩ := (mem_lowerClosure_fiber_iff A F p j).mp hmem
    have hle : Fin.last D ≤ j.castSucc := by
      simpa [hp, haF] using preorderRightKan_le_of_le A F hpa
    exact absurd hle (not_le_of_gt j.castSucc_lt_last)
  · intro hnone
    refine le_antisymm (Fin.le_last _) ?_
    rw [le_preorderRightKan_iff]
    intro b hpb
    by_contra hne
    have hlt : F b < Fin.last D :=
      lt_of_le_of_ne (Fin.le_last _) (fun h ↦ hne (le_of_eq h.symm))
    let j : Fin D := ⟨(F b).val, hlt⟩
    have hj_eq : F b = j.castSucc := Fin.ext rfl
    exact hnone j ((mem_lowerClosure_fiber_iff A F p j).mpr ⟨b, hj_eq, hpb⟩)

/-- When `A` is finite, `OrderHom.preorderRightKan A F p = d.castSucc` holds if and only if `p`
lies below a maximal element of the `d.castSucc`-fiber and below no maximal element of any
earlier fiber `j.castSucc` (`j < d`). -/
theorem preorderRightKan_eq_castSucc_iff_maximals {A : Set P} (hA : A.Finite)
    (F : A → Fin (D + 1)) (p : P) (d : Fin D) :
    preorderRightKan A F p = d.castSucc ↔
      p ∈ (lowerClosure {x | Maximal (· ∈ _root_.Subtype.val '' (F ⁻¹' {d.castSucc})) x} :
          Set P) ∧
        ∀ j : Fin D, j < d →
          p ∉ (lowerClosure {x | Maximal (· ∈ _root_.Subtype.val '' (F ⁻¹' {j.castSucc})) x} :
            Set P) := by
  have hfin : ∀ k : Fin D, (_root_.Subtype.val '' (F ⁻¹' {k.castSucc})).Finite :=
    fun k ↦ hA.subset fun _ ⟨a, _, ha⟩ ↦ ha ▸ a.property
  rw [preorderRightKan_eq_castSucc_iff,
    ← LowerSet.coe_lowerClosure_eq_maximals_of_finite (hfin d)]
  refine and_congr_right fun _ ↦ forall₂_congr fun j _ ↦ ?_
  rw [← LowerSet.coe_lowerClosure_eq_maximals_of_finite (hfin j)]

/-- When `A` is finite, `OrderHom.preorderRightKan A F p = Fin.last D` holds if and only if `p`
avoids the downward closure of the maximal elements of every non-top fiber `j.castSucc`. -/
theorem preorderRightKan_eq_last_iff_maximals {A : Set P} (hA : A.Finite)
    (F : A → Fin (D + 1)) (p : P) :
    preorderRightKan A F p = Fin.last D ↔
      ∀ j : Fin D,
        p ∉ (lowerClosure {x | Maximal (· ∈ _root_.Subtype.val '' (F ⁻¹' {j.castSucc})) x} :
          Set P) := by
  have hfin : ∀ k : Fin D, (_root_.Subtype.val '' (F ⁻¹' {k.castSucc})).Finite :=
    fun k ↦ hA.subset fun _ ⟨a, _, ha⟩ ↦ ha ▸ a.property
  rw [preorderRightKan_eq_last_iff]
  refine forall_congr' fun j ↦ ?_
  rw [← LowerSet.coe_lowerClosure_eq_maximals_of_finite (hfin j)]

end FiberCascade

section GaloisCascade

variable {P : Type*} [Preorder P] {D : ℕ}

/-- Lower Galois cascade `P →o Fin (D + 1)` associated to a monotone family `g : Fin D →o P`,
sending `p : P` to the least `d : Fin D` with `p ≤ g d` (embedded as `d.castSucc`), or
`Fin.last D` if no such `d` exists. -/
noncomputable def galoisCascade (g : Fin D →o P) : P →o Fin (D + 1) where
  toFun p := ⨅ d : {d : Fin D // p ≤ g d}, d.val.castSucc
  monotone' _ _ h :=
    le_iInf fun d ↦ iInf_le (fun j : {j : Fin D // _ ≤
        g j} ↦ j.val.castSucc) ⟨d.val, h.trans d.property⟩

/-- Definitional unfolding of `OrderHom.galoisCascade`. -/
theorem galoisCascade_def (g : Fin D →o P) :
    ⇑(galoisCascade g) = fun p ↦ ⨅ d : {d : Fin D // p ≤ g d}, d.val.castSucc :=
  rfl

/-- Evaluation of `OrderHom.galoisCascade` at `p : P`. -/
@[grind =]
theorem galoisCascade_apply (g : Fin D →o P) (p : P) :
    galoisCascade g p = ⨅ d : {d : Fin D // p ≤ g d}, d.val.castSucc :=
  rfl

/-- `OrderHom.galoisCascade g p ≤ d.castSucc` (`d : Fin D`) if and only if `p ≤ g d`. -/
@[simp, grind =]
theorem galoisCascade_le_castSucc_iff (g : Fin D →o P) (p : P) (d : Fin D) :
    galoisCascade g p ≤ d.castSucc ↔ p ≤ g d := by
  rw [galoisCascade_apply, le_castSucc_iff_lt_succ, iInf_lt_iff]
  constructor
  · rintro ⟨j, hj⟩
    have hj_le : j.val ≤ d := le_castSucc_iff_lt_succ.mpr hj
    exact j.property.trans (g.monotone hj_le)
  · intro hp
    exact ⟨⟨d, hp⟩, le_castSucc_iff_lt_succ.mp le_rfl⟩

/-- `OrderHom.galoisCascade g p = d.castSucc` (`d : Fin D`) if and only if `d` is the least index
in `Fin D` satisfying `p ≤ g d`. -/
theorem galoisCascade_eq_castSucc_iff (g : Fin D →o P) (p : P) (d : Fin D) :
    galoisCascade g p = d.castSucc ↔ p ≤ g d ∧ ∀ j : Fin D, j < d → ¬ p ≤ g j := by
  constructor
  · intro hp
    refine ⟨(galoisCascade_le_castSucc_iff g p d).mp hp.le, fun j hj hle ↦ ?_⟩
    have hlt : galoisCascade g p < d.castSucc :=
      lt_of_le_of_lt ((galoisCascade_le_castSucc_iff g p j).mpr hle)
        (Fin.castSucc_lt_castSucc_iff.mpr hj)
    exact absurd hp (ne_of_lt hlt)
  · rintro ⟨hp, hprev⟩
    refine le_antisymm ((galoisCascade_le_castSucc_iff g p d).mpr hp) ?_
    rw [galoisCascade_apply]
    refine le_iInf fun j ↦ ?_
    by_contra hj
    have hlt : j.val < d := Fin.castSucc_lt_castSucc_iff.mp (lt_of_not_ge hj)
    exact hprev j.val hlt j.property

/-- `OrderHom.galoisCascade g p = Fin.last D` if and only if `p ≤ g d` fails for all
`d : Fin D`. -/
@[simp]
theorem galoisCascade_eq_last_iff (g : Fin D →o P) (p : P) :
    galoisCascade g p = Fin.last D ↔ ∀ d : Fin D, ¬ p ≤ g d := by
  constructor
  · intro hp d hpd
    have hle : Fin.last D ≤ d.castSucc := by
      simpa [hp] using (galoisCascade_le_castSucc_iff g p d).mpr hpd
    exact absurd hle (not_le_of_gt d.castSucc_lt_last)
  · intro hnone
    rw [galoisCascade_apply]
    refine le_antisymm (Fin.le_last _) (le_iInf fun d ↦ ?_)
    exact absurd d.property (hnone d.val)

/-- Right-adjoint lifting of `g : Fin D →o P` to `Fin (D + 1) →o WithTop P`, sending
`d.castSucc ↦ ↑(g d)` and `Fin.last D ↦ ⊤`. -/
def withTopLiftCascade (g : Fin D →o P) : Fin (D + 1) →o WithTop P where
  toFun := Fin.lastCases (motive := fun _ ↦ WithTop P) ⊤ fun d ↦ (g d : WithTop P)
  monotone' := by
    intro i j hij
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
      · simpa using g.monotone (Fin.castSucc_le_castSucc_iff.mp hij)
      · exact absurd hij (not_le_of_gt j'.castSucc_lt_last)
    · rw [Fin.lastCases_last]
      exact le_top

/-- Definitional unfolding of `OrderHom.withTopLiftCascade`. -/
theorem withTopLiftCascade_def (g : Fin D →o P) :
    ⇑(withTopLiftCascade g) =
      Fin.lastCases (motive := fun _ ↦ WithTop P) ⊤ fun d ↦ (g d : WithTop P) :=
  rfl

/-- Evaluation of `OrderHom.withTopLiftCascade` at `d.castSucc`. -/
@[simp, grind =]
theorem withTopLiftCascade_castSucc (g : Fin D →o P) (d : Fin D) :
    withTopLiftCascade g d.castSucc = (g d : WithTop P) := by
  dsimp [withTopLiftCascade]
  exact Fin.lastCases_castSucc d

/-- Evaluation of `OrderHom.withTopLiftCascade` at `Fin.last D`. -/
@[simp, grind =]
theorem withTopLiftCascade_last (g : Fin D →o P) :
    withTopLiftCascade g (Fin.last D) = ⊤ := by
  dsimp [withTopLiftCascade]
  exact Fin.lastCases_last

/-- Extension of `OrderHom.galoisCascade g` to `WithTop P →o Fin (D + 1)` sending `⊤ ↦ Fin.last D`
and `(p : P) ↦ galoisCascade g p`. -/
noncomputable def withTopGaloisCascade (g : Fin D →o P) : WithTop P →o Fin (D + 1) where
  toFun x := x.recTopCoe (Fin.last D) (galoisCascade g)
  monotone' := by
    rintro (_ | p) (_ | q) hpq
    · exact le_rfl
    · exact absurd hpq (WithTop.not_top_le_coe q)
    · exact Fin.le_last _
    · exact (galoisCascade g).monotone (WithTop.coe_le_coe.mp hpq)

/-- Evaluation of `OrderHom.withTopGaloisCascade` at a coerced element `(p : WithTop P)`. -/
@[simp, grind =]
theorem withTopGaloisCascade_coe (g : Fin D →o P) (p : P) :
    withTopGaloisCascade g p = galoisCascade g p :=
  rfl

/-- Evaluation of `OrderHom.withTopGaloisCascade` at `⊤`. -/
@[simp, grind =]
theorem withTopGaloisCascade_top (g : Fin D →o P) :
    withTopGaloisCascade g ⊤ = Fin.last D :=
  rfl

/-- Adjointness equivalence on `P`: `galoisCascade g p ≤ k` if and only if
`(p : WithTop P) ≤ withTopLiftCascade g k`. -/
theorem galoisCascade_le_iff_coe_le_withTopLiftCascade (g : Fin D →o P) (p : P)
    (k : Fin (D + 1)) :
    galoisCascade g p ≤ k ↔ (p : WithTop P) ≤ withTopLiftCascade g k := by
  refine Fin.lastCases ?_ (fun d ↦ ?_) k
  · simp [Fin.le_last]
  · simp

/-- `OrderHom.withTopGaloisCascade g` and `OrderHom.withTopLiftCascade g` form a
`GaloisConnection` between `WithTop P` and `Fin (D + 1)`. -/
theorem galoisConnection_galoisCascade (g : Fin D →o P) :
    GaloisConnection (withTopGaloisCascade g) (withTopLiftCascade g) := by
  intro x k
  induction x using WithTop.recTopCoe with
  | top =>
    refine Fin.lastCases ?_ (fun d ↦ ?_) k
    · simp
    · simp [not_le_of_gt d.castSucc_lt_last]
  | coe p =>
    exact galoisCascade_le_iff_coe_le_withTopLiftCascade g p k

/-- `OrderHom.withTopGaloisCascade g` coincides with `OrderHom.galoisCascade` applied to the
composition of `g` with the canonical embedding `WithTop.coeOrderHom : P ↪o WithTop P`. -/
theorem withTopGaloisCascade_eq_galoisCascade_comp (g : Fin D →o P) :
    withTopGaloisCascade g = galoisCascade (WithTop.coeOrderHom.toOrderHom.comp g) := by
  refine OrderHom.ext _ _ (funext fun x ↦ ?_)
  induction x using WithTop.recTopCoe with
  | top =>
    symm
    rw [withTopGaloisCascade_top, galoisCascade_eq_last_iff]
    intro d h
    exact WithTop.not_top_le_coe (g d) h
  | coe p =>
    refine le_antisymm ?_ ?_
    · rw [withTopGaloisCascade_coe, galoisCascade_apply (WithTop.coeOrderHom.toOrderHom.comp g)]
      refine le_iInf fun d ↦ ?_
      have hp : p ≤ g d.val := WithTop.coe_le_coe.mp d.property
      exact (galoisCascade_le_castSucc_iff g p d.val).mpr hp
    · rw [withTopGaloisCascade_coe, galoisCascade_apply g p]
      refine le_iInf fun d ↦ ?_
      have hp : (p : WithTop P) ≤ (WithTop.coeOrderHom.toOrderHom.comp g) d.val :=
        WithTop.coe_le_coe.mpr d.property
      exact (galoisCascade_le_castSucc_iff (WithTop.coeOrderHom.toOrderHom.comp g) p d.val).mpr hp

/-- Lower Galois connection directly in terms of `OrderHom.galoisCascade` on `WithTop P`. -/
theorem galoisConnection_galoisCascade_comp (g : Fin D →o P) :
    GaloisConnection (galoisCascade (WithTop.coeOrderHom.toOrderHom.comp g))
      (withTopLiftCascade g) := by
  rw [← withTopGaloisCascade_eq_galoisCascade_comp]
  exact galoisConnection_galoisCascade g

/-- If a preorder `P` has no greatest element (`∀ x : P, ∃ y : P, ¬ y ≤ x`), then no pair of
functions `E : P → Fin (D + 1)` and `G : Fin (D + 1) → P` can form a `GaloisConnection E G`. -/
theorem not_exists_galoisConnection_finSucc_of_noTop (hP : ∀ x : P, ∃ y : P, ¬ y ≤ x)
    (D : ℕ) :
    ¬ ∃ (E : P → Fin (D + 1)) (G : Fin (D + 1) → P), GaloisConnection E G := by
  rintro ⟨E, G, hgc⟩
  obtain ⟨y, hy⟩ := hP (G (Fin.last D))
  exact hy ((hgc y (Fin.last D)).mp (Fin.le_last (E y)))

end GaloisCascade

section CautiousApproximation

variable {P : Type*} [Preorder P] {D : ℕ}

/-- A lower Galois cascade `OrderHom.galoisCascade g` bounds `F : A → Fin (D + 1)` from below on
`A` if and only if `g d` is an upper bound of `{a : A | F a ≤ d.castSucc}` for every `d : Fin D`. -/
theorem forall_galoisCascade_le_iff (A : Set P) (F : A → Fin (D + 1)) (g : Fin D →o P) :
    (∀ a : A, galoisCascade g a.val ≤ F a) ↔
      ∀ (a : A) (d : Fin D), F a ≤ d.castSucc → a.val ≤ g d := by
  constructor
  · intro h a d hFa
    exact (galoisCascade_le_castSucc_iff g a.val d).mp ((h a).trans hFa)
  · intro h a
    rcases Fin.eq_castSucc_or_eq_last (F a) with ⟨d, hFa⟩ | hFa
    · rw [hFa]
      exact (galoisCascade_le_castSucc_iff g a.val d).mpr (h a d hFa.le)
    · rw [hFa]
      exact Fin.le_last _

/-- Any family `g : Fin D → P` whose values are least upper bounds of the downward-closed level
sets `{x : P | ∃ hx : x ∈ A, F ⟨x, hx⟩ ≤ d.castSucc}` is automatically monotone. -/
theorem monotone_of_forall_isLUB_le_castSucc (A : Set P) (F : A → Fin (D + 1))
    {g : Fin D → P}
    (hg : ∀ d : Fin D, IsLUB {x : P | ∃ hx : x ∈ A, F ⟨x, hx⟩ ≤ d.castSucc} (g d)) :
    Monotone g := by
  intro d₁ d₂ hd
  refine (hg d₁).2 fun x ⟨hx, hFx⟩ ↦ (hg d₂).1 ⟨hx, hFx.trans ?_⟩
  exact Fin.castSucc_le_castSucc_iff.mpr hd

/-- Under the level-set least-upper-bound condition, `OrderHom.galoisCascade` gives a global lower
bound on `OrderHom.preorderRightKan A F`. -/
theorem galoisCascade_le_preorderRightKan_of_isLUB (A : Set P) (F : A → Fin (D + 1))
    (g : Fin D →o P)
    (hg : ∀ d : Fin D, IsLUB {x : P | ∃ hx : x ∈ A, F ⟨x, hx⟩ ≤ d.castSucc} (g d))
    (p : P) :
    galoisCascade g p ≤ preorderRightKan A F p := by
  refine hom_le_preorderRightKan_iff A F (galoisCascade g) |>.mpr ?_ p
  rw [forall_galoisCascade_le_iff]
  intro a d hFa
  exact (hg d).1 ⟨a.property, hFa⟩

/-- Minimality of the level-set least-upper-bound threshold family `g`: any monotone
`g' : Fin D →o P` satisfying `∀ a : A, galoisCascade g' a.1 ≤ F a` dominates `g` pointwise. -/
theorem le_of_isLUB_of_galoisCascade_le (A : Set P) (F : A → Fin (D + 1)) (g : Fin D → P)
    (hg : ∀ d : Fin D, IsLUB {x : P | ∃ hx : x ∈ A, F ⟨x, hx⟩ ≤ d.castSucc} (g d))
    {g' : Fin D →o P} (hg' : ∀ a : A, galoisCascade g' a.val ≤ F a) (d : Fin D) :
    g d ≤ g' d := by
  refine (hg d).2 fun x ⟨hx, hFx⟩ ↦ ?_
  exact ((forall_galoisCascade_le_iff A F g').mp hg') ⟨x, hx⟩ d hFx

/-- Combined cautious approximation theorem: if `g : Fin D → P` realizes `IsLUB` on every
downward-closed level set `{x : P | ∃ hx : x ∈ A, F ⟨x, hx⟩ ≤ d.castSucc}`, then `g` is
monotone, its induced `OrderHom.galoisCascade` is pointwise below `OrderHom.preorderRightKan A F`
(and below `F` on `A`), and `g` is least among all monotone families satisfying `∀ a, galoisCascade
g' a.1 ≤ F a`. -/
theorem cautious_approximation_of_isLUB (A : Set P) (F : A → Fin (D + 1)) (g : Fin D → P)
    (hg : ∀ d : Fin D, IsLUB {x : P | ∃ hx : x ∈ A, F ⟨x, hx⟩ ≤ d.castSucc} (g d)) :
    ∃ hmono : Monotone g,
      (∀ p : P, galoisCascade ⟨g, hmono⟩ p ≤ preorderRightKan A F p) ∧
        (∀ a : A, galoisCascade ⟨g, hmono⟩ a.val ≤ F a) ∧
          (∀ g' : Fin D →o P, (∀ a : A, galoisCascade g' a.val ≤ F a) →
              ∀ d : Fin D, g d ≤ g' d) := by
  have hmono : Monotone g := monotone_of_forall_isLUB_le_castSucc A F hg
  have hkan : ∀ p : P, galoisCascade ⟨g, hmono⟩ p ≤ preorderRightKan A F p :=
    galoisCascade_le_preorderRightKan_of_isLUB A F ⟨g, hmono⟩ hg
  refine ⟨hmono, hkan, fun a ↦ (hkan a.val).trans (preorderRightKan_le_on A F a), fun g' hg' d ↦ ?_⟩
  exact le_of_isLUB_of_galoisCascade_le A F g hg hg' d

end CautiousApproximation

section SeparationWitnesses

/-- Finite three-point antichain `{(2, 0), (0, 2), (1, 1)}` in `ℕ × ℕ`. -/
def prodNatCascadeSupport : Set (ℕ × ℕ) :=
  {(2, 0), (0, 2), (1, 1)}

/-- Monotone staircase map `prodNatCascadeSupport →o Fin 4` sending `(2, 0) ↦ 0`, `(0, 2) ↦ 1`,
and `(1, 1) ↦ 2`. -/
def prodNatStaircase : prodNatCascadeSupport →o Fin 4 where
  toFun a := if a.val = (2, 0) then 0 else if a.val = (0, 2) then 1 else 2
  monotone' a b hab := by
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    simp only [prodNatCascadeSupport, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact le_rfl | (simp only [Subtype.mk_le_mk, Prod.mk_le_mk] at hab; omega)

@[simp]
theorem prodNatStaircase_apply (a : prodNatCascadeSupport) :
    prodNatStaircase a = if a.val = (2, 0) then 0 else if a.val = (0, 2) then 1 else 2 :=
  rfl

/-- Exact fiber-wise least upper bound map `Fin 3 → ℕ × ℕ` for `OrderHom.prodNatStaircase`. -/
def prodNatFiberLub : Fin 3 → ℕ × ℕ
  | 0 => (2, 0)
  | 1 => (0, 2)
  | 2 => (1, 1)

/-- Monotone downward-closed level-set least upper bound map `Fin 3 →o ℕ × ℕ` for
`OrderHom.prodNatStaircase`. -/
def prodNatPrefixLub : Fin 3 →o ℕ × ℕ where
  toFun
    | 0 => (2, 0)
    | 1 => (2, 2)
    | 2 => (2, 2)
  monotone' a b hab := by
    fin_cases a <;> fin_cases b <;> first | exact le_rfl | exact absurd hab (by decide) | decide

/-- No untopped `GaloisConnection` exists between `ℕ × ℕ` and `Fin (D + 1)`. -/
theorem prodNat_not_exists_galoisConnection (D : ℕ) :
    ¬ ∃ (E : ℕ × ℕ → Fin (D + 1)) (G : Fin (D + 1) → ℕ × ℕ), GaloisConnection E G :=
  not_exists_galoisConnection_finSucc_of_noTop
    (fun x ↦ ⟨(x.1 + 1, x.2 + 1), fun h ↦ by cases x; simp only [Prod.mk_le_mk] at h; omega⟩) D

/-- Each `prodNatFiberLub d` is the least upper bound of the exact `d.castSucc`-fiber of
`OrderHom.prodNatStaircase`. -/
theorem prodNatFiberLub_isLUB (d : Fin 3) :
    IsLUB
      {x : ℕ × ℕ | ∃ hx : x ∈ prodNatCascadeSupport, prodNatStaircase ⟨x, hx⟩ = d.castSucc}
      (prodNatFiberLub d) := by
  have heq : ∀ p : ℕ × ℕ,
      (∃ hx : p ∈ prodNatCascadeSupport, prodNatStaircase ⟨p, hx⟩ = d.castSucc) ↔
        p = prodNatFiberLub d := by
    intro p
    fin_cases d <;> constructor
    · rintro ⟨hp, hval⟩
      simp only [prodNatCascadeSupport, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · rfl
      · simp at hval
      · simp at hval
    · rintro rfl
      exact ⟨by simp [prodNatCascadeSupport, prodNatFiberLub], rfl⟩
    · rintro ⟨hp, hval⟩
      simp only [prodNatCascadeSupport, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · simp at hval
      · rfl
      · simp at hval
    · rintro rfl
      exact ⟨by simp [prodNatCascadeSupport, prodNatFiberLub], rfl⟩
    · rintro ⟨hp, hval⟩
      simp only [prodNatCascadeSupport, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · simp at hval
      · simp at hval
      · rfl
    · rintro rfl
      exact ⟨by simp [prodNatCascadeSupport, prodNatFiberLub], rfl⟩
  have hset :
      {x : ℕ × ℕ | ∃ hx : x ∈ prodNatCascadeSupport, prodNatStaircase ⟨x, hx⟩ = d.castSucc} =
        {prodNatFiberLub d} := by
    ext p
    exact heq p
  rw [hset]
  exact isLUB_singleton

/-- The exact fiber LUB map `OrderHom.prodNatFiberLub` fails to be monotone. -/
theorem not_monotone_prodNatFiberLub : ¬ Monotone prodNatFiberLub := by
  intro hmono
  have hle : prodNatFiberLub 0 ≤ prodNatFiberLub 1 := hmono (by decide : (0 : Fin 3) ≤ 1)
  simp [prodNatFiberLub] at hle

/-- The exact fiber LUB map `OrderHom.prodNatFiberLub` fails the lower approximation condition
`∀ a d, prodNatStaircase a ≤ d.castSucc → a.1 ≤ g d`. -/
theorem prodNatFiberLub_not_approx :
    ∃ (a : prodNatCascadeSupport) (d : Fin 3),
      prodNatStaircase a ≤ d.castSucc ∧ ¬ a.val ≤ prodNatFiberLub d := by
  refine ⟨⟨(2, 0), by simp [prodNatCascadeSupport]⟩, 1, ?_, ?_⟩
  · exact Fin.zero_le _
  · decide

/-- Each `prodNatPrefixLub d` is the least upper bound of the downward-closed level set
`{x : ℕ × ℕ | ∃ hx : x ∈ prodNatCascadeSupport, prodNatStaircase ⟨x, hx⟩ ≤ d.castSucc}`. -/
theorem prodNatPrefixLub_isLUB (d : Fin 3) :
    IsLUB
      {x : ℕ × ℕ | ∃ hx : x ∈ prodNatCascadeSupport, prodNatStaircase ⟨x, hx⟩ ≤ d.castSucc}
      (prodNatPrefixLub d) := by
  fin_cases d
  · refine ⟨?_, ?_⟩
    · rintro x ⟨hx, hFx⟩
      simp only [prodNatCascadeSupport, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact Prod.mk_le_mk.mpr ⟨by omega, by omega⟩
      · simp at hFx
      · simp at hFx
    · intro u hu
      exact hu ⟨show (2, 0) ∈ prodNatCascadeSupport by simp [prodNatCascadeSupport], Fin.zero_le _⟩
  · refine ⟨?_, ?_⟩
    · rintro x ⟨hx, hFx⟩
      simp only [prodNatCascadeSupport, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact Prod.mk_le_mk.mpr ⟨by omega, by omega⟩
      · exact Prod.mk_le_mk.mpr ⟨by omega, by omega⟩
      · simp at hFx
    · intro u hu
      have h0 : (2, 0) ≤ u :=
        hu ⟨show (2, 0) ∈ prodNatCascadeSupport by simp [prodNatCascadeSupport], Fin.zero_le _⟩
      have h1 : (0, 2) ≤ u :=
        hu ⟨show (0, 2) ∈ prodNatCascadeSupport by simp [prodNatCascadeSupport],
          show prodNatStaircase ⟨(0, 2), _⟩ ≤ (1 : Fin 3).castSucc by decide⟩
      exact Prod.mk_le_mk.mpr ⟨h0.1, h1.2⟩
  · refine ⟨?_, ?_⟩
    · rintro x ⟨hx, _⟩
      simp only [prodNatCascadeSupport, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> exact Prod.mk_le_mk.mpr ⟨by omega, by omega⟩
    · intro u hu
      have h0 : (2, 0) ≤ u :=
        hu ⟨show (2, 0) ∈ prodNatCascadeSupport by simp [prodNatCascadeSupport], Fin.zero_le _⟩
      have h1 : (0, 2) ≤ u :=
        hu ⟨show (0, 2) ∈ prodNatCascadeSupport by simp [prodNatCascadeSupport],
          show prodNatStaircase ⟨(0, 2), _⟩ ≤ (2 : Fin 3).castSucc by decide⟩
      exact Prod.mk_le_mk.mpr ⟨h0.1, h1.2⟩

/-- Strict separation between `OrderHom.galoisCascade` and `OrderHom.preorderRightKan`: at
`(1, 1) : ℕ × ℕ`, `galoisCascade prodNatPrefixLub (1, 1) = 1 < 2 = preorderRightKan ... (1, 1)`. -/
theorem galoisCascade_prodNatPrefixLub_lt_preorderRightKan :
    galoisCascade prodNatPrefixLub (1, 1) <
      preorderRightKan prodNatCascadeSupport prodNatStaircase (1, 1) := by
  have hcas : galoisCascade prodNatPrefixLub (1, 1) = 1 := by
    change galoisCascade prodNatPrefixLub (1, 1) = (1 : Fin 3).castSucc
    rw [galoisCascade_eq_castSucc_iff]
    refine ⟨by decide, fun j hj ↦ ?_⟩
    fin_cases j
    · decide
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
  have hkan : preorderRightKan prodNatCascadeSupport prodNatStaircase (1, 1) = 2 := by
    change preorderRightKan prodNatCascadeSupport prodNatStaircase (1, 1) = (2 : Fin 3).castSucc
    rw [preorderRightKan_eq_castSucc_iff]
    constructor
    · rw [mem_lowerClosure_fiber_iff]
      exact ⟨⟨(1, 1), by simp [prodNatCascadeSupport]⟩, rfl, le_rfl⟩
    · intro j hj hmem
      rw [mem_lowerClosure_fiber_iff] at hmem
      rcases hmem with ⟨⟨x, hx⟩, hxF, hle⟩
      simp only [prodNatCascadeSupport, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> simp only [prodNatStaircase_apply] at hxF
      · simp only [Prod.mk_le_mk] at hle; omega
      · simp only [Prod.mk_le_mk] at hle; omega
      · fin_cases j <;> simp at hxF hj
  rw [hcas, hkan]
  decide

/-- At `(0, 3) : ℕ × ℕ`, both `OrderHom.galoisCascade prodNatPrefixLub` and
`OrderHom.preorderRightKan prodNatCascadeSupport prodNatStaircase` equal `Fin.last 3`. -/
theorem galoisCascade_prodNatPrefixLub_eq_last :
    galoisCascade prodNatPrefixLub (0, 3) = Fin.last 3 ∧
      preorderRightKan prodNatCascadeSupport prodNatStaircase (0, 3) = Fin.last 3 := by
  constructor
  · rw [galoisCascade_eq_last_iff]
    intro d
    fin_cases d <;> decide
  · rw [preorderRightKan_eq_last_iff]
    intro j hmem
    rw [mem_lowerClosure_fiber_iff] at hmem
    rcases hmem with ⟨⟨x, hx⟩, _, hle⟩
    simp only [prodNatCascadeSupport, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp only [Prod.mk_le_mk] at hle <;> omega

/-- Non-trivial rectification witness on `{(0, 0), (1, 0)} ⊆ ℕ × ℕ`: for the non-monotone map
sending `(0, 0) ↦ 2` and `(1, 0) ↦ 0` into `Fin 4`, `OrderHom.rectify` strictly decreases the
value at `(0, 0)` from `2` to `0`. -/
theorem rectify_antitone_pair_lt :
    let A : Set (ℕ × ℕ) := {(0, 0), (1, 0)}
    let F : A → Fin 4 := fun a ↦ if a.val = (0, 0) then 2 else 0
    rectify A F ⟨(0, 0), by simp [A]⟩ < F ⟨(0, 0), by simp [A]⟩ := by
  intro A F
  have hrect : rectify A F ⟨(0, 0), by simp [A]⟩ = 0 := by
    refine le_antisymm ?_ (Fin.zero_le _)
    rw [rectify_apply]
    exact iInf_le (fun a : {a : A // (0, 0) ≤ a.val} ↦ F a.val)
      ⟨⟨(1, 0), by simp [A]⟩, by simp⟩
  have hF : F ⟨(0, 0), by simp [A]⟩ = 2 := by simp [F]
  rw [hrect, hF]
  decide

end SeparationWitnesses

end OrderHom
