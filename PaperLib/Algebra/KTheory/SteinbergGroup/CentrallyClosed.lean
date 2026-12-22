module

public import PaperLib.Algebra.KTheory.SteinbergGroup.UnstableK2
public import PaperLib.GroupTheory.GroupExtension.StemExtension

import PaperLib.Algebra.KTheory.SteinbergGroup.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.Commutator.Map
import TauCeti.GroupTheory.Commutator.Product
import TauCeti.GroupTheory.Commutator.Subgroup

/-!
# Central Closedness of Unstable Steinberg Groups in Rank $\ge 5$

This module proves W. van der Kallen's central closedness theorem (1977, Theorem 1) for unstable
Steinberg groups over arbitrary associative unital rings using only standard Lean axioms:

1. **Central closedness of $\mathrm{St}_n(R)$ for $n \ge 5$**:
   Every central extension $q \colon E \to \mathrm{St}_n(R)$ splits uniquely, i.e. the identity
   homomorphism $\mathrm{id} \colon \mathrm{St}_n(R) \to \mathrm{St}_n(R)$ is a universal central
   extension (`PaperLib.AlgebraicKTheory.isUniversalCentralExtension_id_unstableSteinbergGroup`).
2. **Pullback criterion for $\phi_n \colon \mathrm{St}_n(R) \to E_n(R)$**:
   Whenever $n \ge 5$ and the canonical map $\phi_n \colon \mathrm{St}_n(R) \to E_n(R)$ is a
   central extension, it is automatically a universal central extension of $E_n(R)$
   (`PaperLib.AlgebraicKTheory.isUniversalCentralExtension_toElementary_of_isCentralExtension`).

## Main results

* `PaperLib.AlgebraicKTheory.isUniversalCentralExtension_id_unstableSteinbergGroup`: for $n \ge 5$
  and any associative unital ring $R$, $\mathrm{id}_{\mathrm{St}_n(R)}$ is a universal central
  extension.
* `PaperLib.AlgebraicKTheory.isUniversalCentralExtension_toElementary_of_isCentralExtension`: for
  $n \ge 5$, if `toElementary n R` is a central extension, then it is a universal central
  extension.

## References

* W. van der Kallen, *Another presentation for Steinberg groups*, Indagationes Mathematicae
  39(4) (1977), 304–312, Theorem 1.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics, vol. 145, American Mathematical Society, Providence, RI, 2013, Chapter III,
  Proposition 5.5.1.
* Huynh Viet Khanh, Vo Hoang Thanh, *Matrix generators for the unit groups of $L_K(1,d)$*,
  arXiv:2607.10351 (2026) (source licensed under CC BY 4.0).
-/

public section

open PaperLib.Algebra.KTheory

open scoped commutatorElement
open AlgebraicKTheory

universe u w

namespace PaperLib.AlgebraicKTheory

section CommutatorHelpers

private lemma commute_commutatorElement_of_commutatorElement_mem_center
    {E : Type*} [Group E] {g h₁ h₂ : E}
    (h₁c : ⁅g, h₁⁆ ∈ Subgroup.center E) (h₂c : ⁅g, h₂⁆ ∈ Subgroup.center E) :
    Commute g ⁅h₁, h₂⁆ := by
  have hconj (x : E) : g * x * g⁻¹ = ⁅g, x⁆ * x := by
    rw [commutatorElement_def]; group
  have hconj_comm : g * ⁅h₁, h₂⁆ * g⁻¹ = ⁅g * h₁ * g⁻¹, g * h₂ * g⁻¹⁆ := by
    simp only [commutatorElement_def]; group
  have h1 : g * h₁ * g⁻¹ = h₁ * ⁅g, h₁⁆ :=
    (hconj h₁).trans (Subgroup.mem_center_iff.mp h₁c h₁).symm
  have h2 : g * h₂ * g⁻¹ = h₂ * ⁅g, h₂⁆ :=
    (hconj h₂).trans (Subgroup.mem_center_iff.mp h₂c h₂).symm
  have hfixed : g * ⁅h₁, h₂⁆ * g⁻¹ = ⁅h₁, h₂⁆ := by
    rw [hconj_comm, h1, h2]
    exact TauCeti.commutatorElement_mul_mul_of_mem_center h₁c h₂c
  rw [Commute, SemiconjBy]
  calc
    g * ⁅h₁, h₂⁆ = (g * ⁅h₁, h₂⁆ * g⁻¹) * g := by group
    _ = ⁅h₁, h₂⁆ * g := by rw [hfixed]

private lemma commutatorElement_mul_left_eq {E : Type*} [Group E] (x y z : E) :
    ⁅x * y, z⁆ = (x * ⁅y, z⁆ * x⁻¹) * ⁅x, z⁆ := by
  simp only [commutatorElement_def]; group

private lemma commutatorElement_assoc_of_commute {E : Type*} [Group E] {A B C : E}
    (hAC : Commute A C) (hBAB : Commute B ⁅A, B⁆) (hBABC : Commute B ⁅⁅A, B⁆, C⁆) :
    ⁅⁅A, B⁆, C⁆ = ⁅A, ⁅B, C⁆⁆ := by
  have hAC' : A * C * A⁻¹ = C := by
    rw [hAC.eq]; group
  have hAB' : A * B * A⁻¹ = B * ⁅A, B⁆ := by
    rw [hBAB.eq, commutatorElement_def]; group
  have hBABC' : B * ⁅⁅A, B⁆, C⁆ * B⁻¹ = ⁅⁅A, B⁆, C⁆ := by
    rw [hBABC.eq]; group
  have hconj_BC : A * ⁅B, C⁆ * A⁻¹ = ⁅A * B * A⁻¹, A * C * A⁻¹⁆ := by
    simp only [commutatorElement_def]; group
  have hstep : A * ⁅B, C⁆ * A⁻¹ = ⁅⁅A, B⁆, C⁆ * ⁅B, C⁆ := by
    rw [hconj_BC, hAB', hAC', commutatorElement_mul_left_eq, hBABC']
  calc
    ⁅⁅A, B⁆, C⁆ = (⁅⁅A, B⁆, C⁆ * ⁅B, C⁆) * ⁅B, C⁆⁻¹ := by group
    _ = (A * ⁅B, C⁆ * A⁻¹) * ⁅B, C⁆⁻¹ := by rw [← hstep]
    _ = ⁅A, ⁅B, C⁆⁆ := (commutatorElement_def A ⁅B, C⁆).symm

private lemma exists_ne_four {n : ℕ} (hn : 5 ≤ n) (i j k l : Fin n) :
    ∃ m : Fin n, m ≠ i ∧ m ≠ j ∧ m ≠ k ∧ m ≠ l := by
  classical
  let S : Finset (Fin n) := {i, j, k, l}
  have hScard : S.card ≤ 4 := by
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
    simp
  have hlt : S.card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨m, -, hmS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hmS
  exact ⟨m, hmS.1, hmS.2.1, hmS.2.2.1, hmS.2.2.2⟩

end CommutatorHelpers

section CentrallyClosedProof

variable {R : Type u} [Ring R] {n : ℕ}
variable {E : Type w} [Group E] {q : E →* PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R}

private lemma commute_of_map_eq_gen (hn : 5 ≤ n) (hq : q.IsCentralExtension)
    {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hil : i ≠ l)
    {a b : R} {u v : E}
    (hu : q u = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij a)
    (hv : q v = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hkl b) :
    Commute u v := by
  obtain ⟨m, hmi, hmj, hmk, hml⟩ := exists_ne_four hn i j k l
  let s : PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R → E := Function.surjInv hq.surjective
  have hs (x : PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R) : q (s x) = x :=
    Function.surjInv_eq hq.surjective x
  let w₁ : E := s (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hmk.symm b)
  let w₂ : E := s (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hml (1 : R))
  have hqw : q ⁅w₁, w₂⁆ = q v := by
    rw [map_commutatorElement, hs, hs,
      IndexedSteinbergGroup.commutatorElement_gen hmk.symm hml hkl, mul_one, hv]
  have hz : v * ⁅w₁, w₂⁆⁻¹ ∈ Subgroup.center E :=
    hq.ker_le_center (by rw [MonoidHom.mem_ker, map_mul, map_inv, hqw, mul_inv_cancel])
  have hw₁c : ⁅u, w₁⁆ ∈ Subgroup.center E := hq.ker_le_center <| by
    rw [MonoidHom.mem_ker, map_commutatorElement, hu, hs]
    exact IndexedSteinbergGroup.commutatorElement_gen_of_ne hij hmk.symm hjk hmi.symm a b
  have hw₂c : ⁅u, w₂⁆ ∈ Subgroup.center E := hq.ker_le_center <| by
    rw [MonoidHom.mem_ker, map_commutatorElement, hu, hs]
    exact IndexedSteinbergGroup.commutatorElement_gen_of_ne hij hml hmj.symm hil a 1
  have huw : Commute u ⁅w₁, w₂⁆ :=
    commute_commutatorElement_of_commutatorElement_mem_center hw₁c hw₂c
  have huz : Commute u (v * ⁅w₁, w₂⁆⁻¹) := (Subgroup.mem_center_iff.mp hz u)
  have hmul : Commute u ((v * ⁅w₁, w₂⁆⁻¹) * ⁅w₁, w₂⁆) := huz.mul_right huw
  simpa only [inv_mul_cancel_right] using hmul

private lemma commutatorElement_eq_of_distinct_four (hn : 5 ≤ n) (hq : q.IsCentralExtension)
    {i j k l : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hil : i ≠ l) (hjl : j ≠ l) (hlk : l ≠ k) (a b : R)
    {u v w₁ w₂ : E}
    (hu : q u = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij a)
    (hv : q v = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hjk b)
    (hw₁ : q w₁ = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hil (a * b))
    (hw₂ : q w₂ = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hlk 1) :
    ⁅u, v⁆ = ⁅w₁, w₂⁆ := by
  let s : PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R → E := Function.surjInv hq.surjective
  have hs (x : PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R) : q (s x) = x :=
    Function.surjInv_eq hq.surjective x
  let A : E := s (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij a)
  let B : E := s (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hjl b)
  let C : E := s (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hlk 1)
  have hqA : q A = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij a := hs _
  have hqB : q B = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hjl b := hs _
  have hqC : q C = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hlk 1 := hs _
  have hqAB : q ⁅A, B⁆ = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hil (a * b) := by
    rw [map_commutatorElement, hqA, hqB,
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.commutatorElement_gen hij hjl hil]
  have hqBC : q ⁅B, C⁆ = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hjk b := by
    rw [map_commutatorElement, hqB, hqC,
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.commutatorElement_gen hjl hlk hjk, mul_one]
  have hqABC : q ⁅⁅A, B⁆, C⁆ = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hik (a * b) := by
    rw [map_commutatorElement, hqAB, hqC,
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.commutatorElement_gen hil hlk hik, mul_one]
  have hAC : Commute A C := commute_of_map_eq_gen hn hq hij hlk hjl hik hqA hqC
  have hBAB : Commute B ⁅A, B⁆ := commute_of_map_eq_gen hn hq hjl hil hil.symm hjl hqB hqAB
  have hBABC : Commute B ⁅⁅A, B⁆, C⁆ := commute_of_map_eq_gen hn hq hjl hik hil.symm hjk hqB hqABC
  have hassoc : ⁅⁅A, B⁆, C⁆ = ⁅A, ⁅B, C⁆⁆ :=
    commutatorElement_assoc_of_commute hAC hBAB hBABC
  have hlhs : ⁅u, v⁆ = ⁅A, ⁅B, C⁆⁆ :=
    MonoidHom.commutatorElement_eq_of_ker_le_center hq.ker_le_center
      (hu.trans hqA.symm) (hv.trans hqBC.symm)
  have hrhs : ⁅w₁, w₂⁆ = ⁅⁅A, B⁆, C⁆ :=
    MonoidHom.commutatorElement_eq_of_ker_le_center hq.ker_le_center
      (hw₁.trans hqAB.symm) (hw₂.trans hqC.symm)
  rw [hlhs, hrhs, hassoc]

private noncomputable def liftedGen (hn : 5 ≤ n) (hq : q.IsCentralExtension)
    {i j : Fin n} (_hij : i ≠ j) (r : R) : E :=
  let h := exists_ne_four hn i j i j
  let k : Fin n := h.choose
  let hk : k ≠ i ∧ k ≠ j ∧ k ≠ i ∧ k ≠ j := h.choose_spec
  let s : PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R → E := Function.surjInv hq.surjective
  ⁅s (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hk.1.symm r),
    s (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hk.2.1 1)⁆

private lemma map_liftedGen (hn : 5 ≤ n) (hq : q.IsCentralExtension)
    {i j : Fin n} (hij : i ≠ j) (r : R) :
    q (liftedGen hn hq hij r) = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij r := by
  dsimp only [liftedGen]
  rw [map_commutatorElement, Function.surjInv_eq hq.surjective, Function.surjInv_eq hq.surjective,
    PaperLib.Algebra.KTheory.IndexedSteinbergGroup.commutatorElement_gen _ _ hij, mul_one]

private lemma liftedGen_eq_commutatorElement (hn : 5 ≤ n) (hq : q.IsCentralExtension)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) (r : R)
    {u v : E}
    (hu : q u = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hik r)
    (hv : q v = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hkj 1) :
    liftedGen hn hq hij r = ⁅u, v⁆ := by
  dsimp only [liftedGen]
  set h := exists_ne_four hn i j i j
  set k₀ : Fin n := h.choose
  have hk₀i : i ≠ k₀ := h.choose_spec.1.symm
  have hk₀j : k₀ ≠ j := h.choose_spec.2.1
  let s : PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R → E := Function.surjInv hq.surjective
  have hs (x : PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R) : q (s x) = x :=
    Function.surjInv_eq hq.surjective x
  by_cases hk : k₀ = k
  · subst hk
    exact MonoidHom.commutatorElement_eq_of_ker_le_center hq.ker_le_center
      ((hs _).trans hu.symm) ((hs _).trans hv.symm)
  · exact commutatorElement_eq_of_distinct_four hn hq hk₀i hk₀j hij hik hk hkj r 1
      (hs _) (hs _) (by simpa only [mul_one] using hu) hv

private lemma liftedGen_add (hn : 5 ≤ n) (hq : q.IsCentralExtension)
    {i j : Fin n} (hij : i ≠ j) (a b : R) :
    liftedGen hn hq hij a * liftedGen hn hq hij b = liftedGen hn hq hij (a + b) := by
  obtain ⟨k, hki, hkj, -, -⟩ := exists_ne_four hn i j i j
  let s : PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R → E := Function.surjInv hq.surjective
  have hs (x : PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R) : q (s x) = x :=
    Function.surjInv_eq hq.surjective x
  let u₁ : E := s (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hki.symm a)
  let u₂ : E := s (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hki.symm b)
  let v : E := s (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hkj 1)
  have hqu₁ : q u₁ = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hki.symm a := hs _
  have hqu₂ : q u₂ = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hki.symm b := hs _
  have hqv : q v = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hkj 1 := hs _
  have hqu₁₂ : q (u₁ * u₂) = IndexedSteinbergGroup.gen hki.symm (a + b) := by
    rw [map_mul, hqu₁, hqu₂, PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen_mul_gen]
  have ha : liftedGen hn hq hij a = ⁅u₁, v⁆ :=
    liftedGen_eq_commutatorElement hn hq hij hki.symm hkj a hqu₁ hqv
  have hb : liftedGen hn hq hij b = ⁅u₂, v⁆ :=
    liftedGen_eq_commutatorElement hn hq hij hki.symm hkj b hqu₂ hqv
  have hab : liftedGen hn hq hij (a + b) = ⁅u₁ * u₂, v⁆ :=
    liftedGen_eq_commutatorElement hn hq hij hki.symm hkj (a + b) hqu₁₂ hqv
  have hqu₂v : q ⁅u₂, v⁆ = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij b := by
    rw [← hb, map_liftedGen]
  have hcomm1 : Commute u₁ ⁅u₂, v⁆ :=
    commute_of_map_eq_gen hn hq hki.symm hij hki hij hqu₁ hqu₂v
  have hcomm2 : Commute (liftedGen hn hq hij a) (liftedGen hn hq hij b) :=
    commute_of_map_eq_gen hn hq hij hij hij.symm hij
      (map_liftedGen hn hq hij a) (map_liftedGen hn hq hij b)
  have hconj : u₁ * ⁅u₂, v⁆ * u₁⁻¹ = ⁅u₂, v⁆ := by
    rw [hcomm1.eq]; group
  rw [hab, commutatorElement_mul_left_eq, hconj, ← ha, ← hb, hcomm2.eq]

private lemma liftedGen_comm (hn : 5 ≤ n) (hq : q.IsCentralExtension)
    {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hil : i ≠ l) (a b : R) :
    Commute (liftedGen hn hq hij a) (liftedGen hn hq hkl b) :=
  commute_of_map_eq_gen hn hq hij hkl hjk hil
    (map_liftedGen hn hq hij a) (map_liftedGen hn hq hkl b)

private lemma liftedGen_chevalley (hn : 5 ≤ n) (hq : q.IsCentralExtension)
    {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : R) :
    ⁅liftedGen hn hq hij a, liftedGen hn hq hjk b⁆ = liftedGen hn hq hik (a * b) := by
  obtain ⟨l, hli, hlj, hlk, -⟩ := exists_ne_four hn i j k i
  let s : PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R → E := Function.surjInv hq.surjective
  have hs (x : PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R) : q (s x) = x :=
    Function.surjInv_eq hq.surjective x
  let w₁ : E := s (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hli.symm (a * b))
  let w₂ : E := s (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hlk 1)
  have h1 : ⁅liftedGen hn hq hij a, liftedGen hn hq hjk b⁆ = ⁅w₁, w₂⁆ :=
    commutatorElement_eq_of_distinct_four hn hq hij hjk hik hli.symm hlj.symm hlk a b
      (map_liftedGen hn hq hij a) (map_liftedGen hn hq hjk b) (hs _) (hs _)
  have h2 : liftedGen hn hq hik (a * b) = ⁅w₁, w₂⁆ :=
    liftedGen_eq_commutatorElement hn hq hik hli.symm hlk (a * b) (hs _) (hs _)
  rw [h1, h2]

end CentrallyClosedProof

/-- **Central closedness of unstable Steinberg groups** (van der Kallen 1977, Theorem 1):
for every associative unital ring $R$ and every integer $n \ge 5$, the identity homomorphism on
$\mathrm{St}_n(R)$ is a universal central extension; equivalently, every central extension of
$\mathrm{St}_n(R)$ admits a unique splitting homomorphism. -/
theorem isUniversalCentralExtension_id_unstableSteinbergGroup
    {R : Type u} [Ring R] {n : ℕ} (hn : 5 ≤ n) :
    (MonoidHom.id (UnstableSteinbergGroup n R)).IsUniversalCentralExtension.{w} where
  isCentralExtension :=
    ⟨Function.surjective_id, by rw [MonoidHom.ker_id]; exact bot_le⟩
  existsUnique_comp_eq := by
    intro E _ q hq
    let f : PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R →* E :=
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.lift
        (liftedGen hn hq)
        (fun hij a b ↦ liftedGen_add hn hq hij a b)
        (fun hij hkl hjk hil a b ↦ liftedGen_comm hn hq hij hkl hjk hil a b)
        (fun hij hjk hik a b ↦ liftedGen_chevalley hn hq hij hjk hik a b)
    have hqf : q.comp f = MonoidHom.id (PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R) := by
      ext i j hij r
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, f,
        PaperLib.Algebra.KTheory.IndexedSteinbergGroup.lift_gen]
      exact map_liftedGen hn hq hij r
    have : Group.IsPerfect (PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R) :=
      PaperLib.Algebra.KTheory.UnstableSteinbergGroup.isPerfect R (by omega)
    exact ⟨f, hqf, fun g hg ↦
      MonoidHom.eq_of_comp_eq_of_ker_le_center hq.ker_le_center (hg.trans hqf.symm)⟩

/-- For every associative unital ring $R$ and every integer $n \ge 5$, if the canonical
homomorphism $\phi_n \colon \mathrm{St}_n(R) \to E_n(R)$ is a central extension, then it is a
universal central extension of $E_n(R)$. -/
theorem isUniversalCentralExtension_toElementary_of_isCentralExtension
    {R : Type u} [Ring R] {n : ℕ} (hn : 5 ≤ n)
    (hce : (toElementary n R).IsCentralExtension) :
    (toElementary n R).IsUniversalCentralExtension.{w} where
  isCentralExtension := hce
  existsUnique_comp_eq := by
    intro E' _ q hq
    let P : Subgroup (PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R × E') :=
      { carrier := {p | toElementary n R p.1 = q p.2}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          change toElementary n R (a.1 * b.1) = q (a.2 * b.2)
          rw [map_mul, map_mul, ha, hb]
        inv_mem' := fun {a} ha ↦ by
          change toElementary n R a.1⁻¹ = q a.2⁻¹
          rw [map_inv, map_inv, ha] }
    let p₁ : ↥P →* UnstableSteinbergGroup n R := (MonoidHom.fst _ _).comp P.subtype
    let p₂ : ↥P →* E' := (MonoidHom.snd _ _).comp P.subtype
    have hp₁ : p₁.IsCentralExtension := by
      refine ⟨fun x ↦ ?_, fun z hz ↦ Subgroup.mem_center_iff.mpr fun y ↦ ?_⟩
      · obtain ⟨e, he⟩ := hq.surjective (toElementary n R x)
        exact ⟨⟨(x, e), he.symm⟩, rfl⟩
      · have hz1 : z.val.1 = 1 := hz
        have hqz2 : q z.val.2 = 1 := by
          have hrel : toElementary n R z.val.1 = q z.val.2 := z.property
          rw [hz1, map_one] at hrel
          exact hrel.symm
        have hz2 : z.val.2 ∈ Subgroup.center E' := hq.ker_le_center hqz2
        exact Subtype.ext (Prod.ext (by simp [hz1]) (Subgroup.mem_center_iff.mp hz2 y.val.2))
    have huid := isUniversalCentralExtension_id_unstableSteinbergGroup.{u, max u w} (R := R) hn
    obtain ⟨g, hg, -⟩ := huid.existsUnique_comp_eq hp₁
    let f : PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R →* E' := p₂.comp g
    have hqf : q.comp f = toElementary n R := by
      refine MonoidHom.ext fun x ↦ ?_
      have h1 : (g x).val.1 = x := DFunLike.congr_fun hg x
      have hrel : toElementary n R (g x).val.1 = q (g x).val.2 := (g x).property
      change q (g x).val.2 = toElementary n R x
      rw [← hrel, h1]
    have : Group.IsPerfect (PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R) :=
      PaperLib.Algebra.KTheory.UnstableSteinbergGroup.isPerfect R (by omega)
    exact ⟨f, hqf, fun f' hf' ↦
      MonoidHom.eq_of_comp_eq_of_ker_le_center hq.ker_le_center (hf'.trans hqf.symm)⟩

end PaperLib.AlgebraicKTheory

end
