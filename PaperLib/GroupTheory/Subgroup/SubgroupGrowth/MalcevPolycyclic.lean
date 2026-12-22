module

public import PaperLib.GroupTheory.SubgroupGrowth.PolynomialGrowth
public import Mathlib.GroupTheory.Nilpotent

import PaperLib.GroupTheory.Subgroup.SubgroupGrowth.MalcevLinear
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.GroupTheory.Torsion
import Mathlib.GroupTheory.Solvable

/-!
# Mal'cev's Theorem and Fitting Structure for Virtually Polycyclic Groups

This module establishes classical structural theorems for polycyclic and virtually polycyclic
groups:

1. **Noetherianity** (`PaperLib.fg_subgroup_of_isVirtuallyPolycyclic`,
   `PaperLib.exists_maximal_of_isVirtuallyPolycyclic`): every subgroup of a virtually polycyclic
   group is finitely generated, hence the subgroup lattice satisfies ACC.
2. **Fitting's Theorem & Self-Centralizer Lemma** (`PaperLib.isNilpotent_sup_of_normal`,
   `PaperLib.exists_fittingSubgroup_of_isPolycyclic`): every polycyclic group `H` has a unique
   maximal normal nilpotent subgroup `F` (the Fitting subgroup), which is characteristic in `H`
   and satisfies `C_H(F) ≤ F`.
3. **Mal'cev's Nilpotent-by-Abelian Structure Theorem** (building on `MalcevLinear`)
   (`PaperLib.exists_malcev_nilpotent_by_abelian_of_isVirtuallyPolycyclic`): every virtually
   polycyclic group `G` with no nontrivial finite normal subgroups admits finite-index normal
   `H ◁ G` and `F ◁ G` (`F ≤ H`) such that `F` is torsion-free f.g. nilpotent, `C_H(F) ≤ F`,
   `[H, H] ≤ F`, and `H / F` is torsion-free f.g. abelian.

## References

- A. I. Mal'cev, *On certain classes of infinite solvable groups*, Mat. Sbornik N.S. **28 (70)**
  (1951), 567–588; English transl., Amer. Math. Soc. Transl. (2) **2** (1956), 1–21.
- D. Segal, *Polycyclic Groups*, Cambridge Tracts in Mathematics **82**, Cambridge University
  Press, 1983, Chapters 1–3.
- D. Segal, *Words: Notes on Verbal Width in Groups*, LMS Lecture Note Series **361**, Cambridge
  University Press, 2009, Chapter 4.
-/

open scoped commutatorElement

namespace PaperLib

/-! ### Section 1: Noetherianity of Virtually Polycyclic Groups -/

section Noetherianity

/-- Every subgroup of a virtually polycyclic group is finitely generated. -/
public theorem fg_subgroup_of_isVirtuallyPolycyclic {G : Type*} [Group G]
    [Group.IsVirtuallyPolycyclic G] (K : Subgroup G) : Group.FG K := by
  classical
  obtain ⟨H, hH_fi, hH_poly⟩ := Group.IsVirtuallyPolycyclic.exists_finiteIndex_isPolycyclic (G := G)
  have : H.FiniteIndex := hH_fi
  have : Group.IsPolycyclic H := hH_poly
  let KH : Subgroup H := K.subgroupOf H
  have : Group.IsPolycyclic KH := Group.IsPolycyclic.subgroup KH
  have hKH_fg : Group.FG KH := Group.IsPolycyclic.fg
  obtain ⟨_, S, _, hS⟩ := Group.fg_iff'.mp hKH_fg
  have hQ_fin : Finite (K ⧸ H.subgroupOf K) := by
    have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
    let φ : K ⧸ H.subgroupOf K → G ⧸ H :=
      Quotient.lift (fun k : K ↦ QuotientGroup.mk k.val) fun a b h ↦ by
        have hab : a⁻¹ * b ∈ H.subgroupOf K := QuotientGroup.leftRel_apply.mp h
        exact QuotientGroup.eq.mpr hab
    have hφ : Function.Injective φ := fun q₁ q₂ h ↦ by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₂
      change (QuotientGroup.mk a.val : G ⧸ H) = QuotientGroup.mk b.val at h
      have hab : a.val⁻¹ * b.val ∈ H := QuotientGroup.eq.mp h
      exact QuotientGroup.eq.mpr hab
    exact Finite.of_injective φ hφ
  have : Fintype (K ⧸ H.subgroupOf K) := Fintype.ofFinite _
  choose rep hrep using QuotientGroup.mk_surjective (s := H.subgroupOf K)
  let S_K : Finset K := S.image (fun x : KH ↦ ⟨x.val.val, x.property⟩)
  let R_K : Finset K := Finset.univ.image rep
  refine Group.fg_iff'.mpr ⟨(S_K ∪ R_K).card, S_K ∪ R_K, rfl, ?_⟩
  rw [eq_top_iff]
  intro k _
  let q : K ⧸ H.subgroupOf K := QuotientGroup.mk k
  have hr_mem : rep q ∈ Subgroup.closure (↑(S_K ∪ R_K) : Set K) :=
    Subgroup.subset_closure (by simp [R_K])
  have hdiff : (rep q)⁻¹ * k ∈ H.subgroupOf K := QuotientGroup.eq.mp (hrep q)
  have hdiffH : ((rep q)⁻¹ * k).val ∈ H := hdiff
  have hmem_KH : (⟨⟨((rep q)⁻¹ * k).val, hdiffH⟩, ((rep q)⁻¹ * k).property⟩ : KH) ∈
      Subgroup.closure (S : Set KH) := by
    rw [hS]; trivial
  have hmap_le : (Subgroup.closure (S : Set KH)).map
      ({ toFun := fun x : KH ↦ (⟨x.val.val, x.property⟩ : K)
         map_one' := rfl
         map_mul' := fun _ _ ↦ rfl } : KH →* K) ≤
      Subgroup.closure (↑(S_K ∪ R_K) : Set K) := by
    rw [MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    refine Subgroup.subset_closure ?_
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, S_K, Finset.mem_image]
    exact Or.inl ⟨x, hx, rfl⟩
  have hdiff_mem : (rep q)⁻¹ * k ∈ Subgroup.closure (↑(S_K ∪ R_K) : Set K) :=
    hmap_le ⟨⟨⟨((rep q)⁻¹ * k).val, hdiffH⟩, ((rep q)⁻¹ * k).property⟩, hmem_KH, rfl⟩
  have hprod := (Subgroup.closure (↑(S_K ∪ R_K) : Set K)).mul_mem hr_mem hdiff_mem
  simpa [mul_assoc] using hprod

/-- Ascending chain condition (ACC) on subgroups of a virtually polycyclic group: every nonempty
family of subgroups contains a maximal element. -/
public theorem exists_maximal_of_isVirtuallyPolycyclic {G : Type*} [Group G]
    [Group.IsVirtuallyPolycyclic G] (P : Subgroup G → Prop) (hne : ∃ H, P H) :
    ∃ M, P M ∧ ∀ K, P K → M ≤ K → K = M := by
  by_contra hno
  push Not at hno
  have hstep : ∀ H, P H → ∃ K, P K ∧ H < K := by
    intro H hH
    obtain ⟨K, hPK, hHK, hne'⟩ := hno H hH
    exact ⟨K, hPK, lt_of_le_of_ne hHK (Ne.symm hne')⟩
  obtain ⟨H₀, hH₀⟩ := hne
  let chain : ℕ → {H : Subgroup G // P H} :=
    Nat.rec ⟨H₀, hH₀⟩ fun _ cur ↦
      ⟨(hstep cur.val cur.property).choose, (hstep cur.val cur.property).choose_spec.1⟩
  have hlt : ∀ n : ℕ, (chain n).val < (chain (n + 1)).val := fun n ↦
    (hstep (chain n).val (chain n).property).choose_spec.2
  have hmono : Monotone (fun n ↦ (chain n).val) :=
    monotone_nat_of_le_succ fun n ↦ le_of_lt (hlt n)
  let U : Subgroup G := ⨆ n : ℕ, (chain n).val
  have hU_fg : Group.FG U := fg_subgroup_of_isVirtuallyPolycyclic U
  obtain ⟨_, S, _, hS⟩ := Group.fg_iff'.mp hU_fg
  have hmem_U : ∀ x : G, x ∈ U ↔ ∃ n : ℕ, x ∈ (chain n).val := by
    intro x
    have hdir : Directed (· ≤ ·) (fun n ↦ (chain n).val) := hmono.directed_le
    exact Subgroup.mem_iSup_of_directed hdir
  have hex : ∀ s : {y // y ∈ S}, ∃ n : ℕ, s.val.val ∈ (chain n).val :=
      fun s ↦ (hmem_U s.val.val).mp s.val.property
  choose idx hidx using hex
  let N : ℕ := S.attach.sup fun s ↦ idx s
  have hU_le : U ≤ (chain N).val := by
    intro x hx
    have hxU : (⟨x, hx⟩ : U) ∈ Subgroup.closure (S : Set U) := by rw [hS]; trivial
    let emb : U →* G := U.subtype
    have hle : (Subgroup.closure (S : Set U)).map emb ≤ (chain N).val := by
      rw [MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨s, hs, rfl⟩
      have hleN : idx ⟨s, hs⟩ ≤ N :=
        Finset.le_sup (f := fun t : {y // y ∈ S} ↦ idx t) (Finset.mem_attach S ⟨s, hs⟩)
      exact hmono hleN (hidx ⟨s, hs⟩)
    exact hle ⟨⟨x, hx⟩, hxU, rfl⟩
  have hN1_le : (chain (N + 1)).val ≤ (chain N).val :=
    (le_iSup (fun n ↦ (chain n).val) (N + 1)).trans hU_le
  exact not_lt_of_ge hN1_le (hlt N)

end Noetherianity

/-! ### Section 2: Fitting's Theorem and Self-Centralizer Lemma -/

section FittingTheory

/-- **Fitting's Theorem**: the join `A ⊔ B` of two normal nilpotent subgroups `A, B ◁ H` is
nilpotent. -/
public theorem isNilpotent_sup_of_normal {H : Type*} [Group H]
    (A B : Subgroup H) [A.Normal] [B.Normal] [Group.IsNilpotent A] [Group.IsNilpotent B] :
    Group.IsNilpotent ↥(A ⊔ B) := by
  obtain ⟨cA, hcA⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries A).mp inferInstance
  obtain ⟨cB, hcB⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries B).mp inferInstance
  -- Define Φ i j: Φ (i+1) 0 = γ_i(A), Φ 0 (j+1) = γ_j(B), Φ (i+1) (j+1) = γ_i(A) ⊓ γ_j(B).
  let Φ : ℕ → ℕ → Subgroup H := fun i j ↦
    match i, j with
    | 0, 0 => ⊤
    | i + 1, 0 => A.lowerCentralSeries i
    | 0, j + 1 => B.lowerCentralSeries j
    | i + 1, j + 1 => A.lowerCentralSeries i ⊓ B.lowerCentralSeries j
  have hΦnorm : ∀ i j, (Φ i j).Normal := fun i j ↦ by
    cases i with
    | zero =>
      cases j with
      | zero => exact inferInstance
      | succ j => exact inferInstance
    | succ i =>
      cases j with
      | zero => exact inferInstance
      | succ j => exact Subgroup.normal_inf_normal _ _
  have hΦA : ∀ i j, 0 < i + j → ⁅Φ i j, A⁆ ≤ Φ (i + 1) j := by
    intro i j hij
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        refine le_inf ?_ ?_
        · exact Subgroup.commutator_le_right _ _
        · exact Subgroup.commutator_le_left _ _
    | succ i =>
      cases j with
      | zero =>
        change ⁅A.lowerCentralSeries i, A⁆ ≤ A.lowerCentralSeries (i + 1)
        rw [Subgroup.lowerCentralSeries_succ]
      | succ j =>
        refine le_inf ?_ ?_
        · rw [Subgroup.lowerCentralSeries_succ]
          exact Subgroup.commutator_mono_left inf_le_left
        · exact (Subgroup.commutator_mono_left inf_le_right).trans
            (Subgroup.commutator_le_left _ _)
  have hΦB : ∀ i j, 0 < i + j → ⁅Φ i j, B⁆ ≤ Φ i (j + 1) := by
    intro i j hij
    cases j with
    | zero =>
      cases i with
      | zero => omega
      | succ i =>
        refine le_inf ?_ ?_
        · exact Subgroup.commutator_le_left _ _
        · exact Subgroup.commutator_le_right _ _
    | succ j =>
      cases i with
      | zero =>
        change ⁅B.lowerCentralSeries j, B⁆ ≤ B.lowerCentralSeries (j + 1)
        rw [Subgroup.lowerCentralSeries_succ]
      | succ i =>
        refine le_inf ?_ ?_
        · exact (Subgroup.commutator_mono_left inf_le_left).trans
            (Subgroup.commutator_le_left _ _)
        · rw [Subgroup.lowerCentralSeries_succ]
          exact Subgroup.commutator_mono_left inf_le_right
  let S : ℕ → Subgroup H := fun n ↦ ⨆ i : Fin (n + 2), Φ i.val (n + 1 - i.val)
  have hSnorm : ∀ n, (S n).Normal := fun n ↦ by
    refine ⟨fun x hx g ↦ ?_⟩
    have hle : (S n).map (MulAut.conj g).toMonoidHom ≤ S n := by
      rw [Subgroup.map_iSup]
      refine iSup_le fun i ↦ ?_
      refine le_trans ?_ (le_iSup (fun j : Fin (n + 2) ↦ Φ j.val (n + 1 - j.val)) i)
      rintro _ ⟨y, hy, rfl⟩
      exact (hΦnorm i.val (n + 1 - i.val)).conj_mem y hy g
    exact hle ⟨x, hx, rfl⟩
  have hcomm_sup : ∀ (N : Subgroup H) [N.Normal] (K : Subgroup H) [K.Normal],
      ⁅N, A⁆ ≤ K → ⁅N, B⁆ ≤ K → ⁅N, A ⊔ B⁆ ≤ K := by
    intro N _ K _ hNA hNB
    rw [Subgroup.commutator_le]
    intro x hx y hy
    have hAB : ∀ z ∈ A ⊔ B, ⁅x, z⁆ ∈ K := by
      let T : Subgroup H :=
        { carrier := {z : H | ⁅x, z⁆ ∈ K}
          one_mem' := by simp
          mul_mem' := by
            intro z₁ z₂ hz₁ hz₂
            change ⁅x, z₁ * z₂⁆ ∈ K
            rw [commutatorElement_mul_right_eq_mul_conj]
            have hconj : z₁ * ⁅x, z₂⁆ * z₁⁻¹ ∈ K := ‹K.Normal›.conj_mem _ hz₂ z₁
            have heq : ⁅x, z₁⁆ * (z₁ * ⁅x, z₂⁆ * z₁⁻¹) = ⁅x, z₁⁆ * z₁ * ⁅x, z₂⁆ * z₁⁻¹ := by group
            rw [← heq]
            exact K.mul_mem hz₁ hconj
          inv_mem' := by
            intro z hz
            change ⁅x, z⁻¹⁆ ∈ K
            rw [commutatorElement_inv_right, ← commutatorElement_inv]
            simpa using ‹K.Normal›.conj_mem _ (K.inv_mem hz) z⁻¹ }
      have hle : A ⊔ B ≤ T := sup_le
        (fun a ha ↦ hNA (Subgroup.commutator_mem_commutator hx ha))
        (fun b hb ↦ hNB (Subgroup.commutator_mem_commutator hx hb))
      exact fun z hz ↦ hle hz
    exact hAB y hy
  have hS_step : ∀ n, ⁅S n, A ⊔ B⁆ ≤ S (n + 1) := by
    intro n
    have := hSnorm n
    have := hSnorm (n + 1)
    refine hcomm_sup (S n) (S (n + 1)) ?_ ?_
    · rw [Subgroup.commutator_le]
      intro x hx a ha
      have hT : S n ≤ { carrier := {z : H | ⁅z, a⁆ ∈ S (n + 1)}
                        one_mem' := by simp
                        mul_mem' := by
                          intro z₁ z₂ hz₁ hz₂
                          change ⁅z₁ * z₂, a⁆ ∈ S (n + 1)
                          rw [commutatorElement_mul_left_eq_conj_mul]
                          exact (S (n + 1)).mul_mem ((hSnorm (n + 1)).conj_mem _ hz₂ z₁) hz₁
                        inv_mem' := by
                          intro z hz
                          change ⁅z⁻¹, a⁆ ∈ S (n + 1)
                          rw [commutatorElement_inv_left, ← commutatorElement_inv]
                          simpa using
                            (hSnorm (n + 1)).conj_mem _ ((S (n + 1)).inv_mem hz) z⁻¹ } := by
        refine iSup_le fun i z hz ↦ ?_
        have h1 : ⁅z, a⁆ ∈ Φ (i.val + 1) (n + 1 - i.val) :=
          hΦA i.val (n + 1 - i.val) (by omega) (Subgroup.commutator_mem_commutator hz ha)
        have hidx : n + 1 + 1 - (i.val + 1) = n + 1 - i.val := by omega
        have h2 : Φ (i.val + 1) (n + 1 - i.val) ≤ S (n + 1) := by
          rw [← hidx]
          exact le_iSup (fun j : Fin (n + 3) ↦ Φ j.val (n + 1 + 1 - j.val)) ⟨i.val + 1, by omega⟩
        exact h2 h1
      exact hT hx
    · rw [Subgroup.commutator_le]
      intro x hx b hb
      have hT : S n ≤ { carrier := {z : H | ⁅z, b⁆ ∈ S (n + 1)}
                        one_mem' := by simp
                        mul_mem' := by
                          intro z₁ z₂ hz₁ hz₂
                          change ⁅z₁ * z₂, b⁆ ∈ S (n + 1)
                          rw [commutatorElement_mul_left_eq_conj_mul]
                          exact (S (n + 1)).mul_mem ((hSnorm (n + 1)).conj_mem _ hz₂ z₁) hz₁
                        inv_mem' := by
                          intro z hz
                          change ⁅z⁻¹, b⁆ ∈ S (n + 1)
                          rw [commutatorElement_inv_left, ← commutatorElement_inv]
                          simpa using
                            (hSnorm (n + 1)).conj_mem _ ((S (n + 1)).inv_mem hz) z⁻¹ } := by
        refine iSup_le fun i z hz ↦ ?_
        have h1 : ⁅z, b⁆ ∈ Φ i.val (n + 1 - i.val + 1) :=
          hΦB i.val (n + 1 - i.val) (by omega) (Subgroup.commutator_mem_commutator hz hb)
        have hidx : n + 1 + 1 - i.val = n + 1 - i.val + 1 := by omega
        have h2 : Φ i.val (n + 1 - i.val + 1) ≤ S (n + 1) := by
          rw [← hidx]
          exact le_iSup (fun j : Fin (n + 3) ↦ Φ j.val (n + 1 + 1 - j.val)) ⟨i.val, by omega⟩
        exact h2 h1
      exact hT hx
  have hle_S : ∀ n, (A ⊔ B).lowerCentralSeries n ≤ S n := by
    intro n
    induction n with
    | zero =>
      rw [Subgroup.lowerCentralSeries_zero]
      refine sup_le ?_ ?_
      · have hA1 : A ≤ Φ 1 0 := by simp [Φ]
        have hle : Φ 1 0 ≤ S 0 := by
          simpa [S] using le_iSup (fun j : Fin (0 + 2) ↦ Φ j.val (0 + 1 - j.val)) ⟨1, by omega⟩
        exact hA1.trans hle
      · have hB1 : B ≤ Φ 0 1 := by simp [Φ]
        have hle : Φ 0 1 ≤ S 0 := by
          simpa [S] using le_iSup (fun j : Fin (0 + 2) ↦ Φ j.val (0 + 1 - j.val)) ⟨0, by omega⟩
        exact hB1.trans hle
    | succ n ih =>
      rw [Subgroup.lowerCentralSeries_succ]
      exact (Subgroup.commutator_mono_left ih).trans (hS_step n)
  have hS_bot : S (cA + cB) = ⊥ := by
    rw [eq_bot_iff]
    refine iSup_le fun i ↦ ?_
    by_cases hi : cA + 1 ≤ i.val
    · obtain ⟨r, hr⟩ : ∃ r, i.val = r + 1 := ⟨i.val - 1, by omega⟩
      have hAr : A.lowerCentralSeries r = ⊥ :=
        eq_bot_iff.mpr ((Subgroup.lowerCentralSeries_antitone A (by omega)).trans hcA.le)
      cases hj : cA + cB + 1 - i.val with
      | zero => rw [hr]; exact hAr.le
      | succ k => rw [hr]; exact inf_le_left.trans hAr.le
    · obtain ⟨s, hs⟩ : ∃ s, cA + cB + 1 - i.val = s + 1 := ⟨cA + cB - i.val, by omega⟩
      have hBs : B.lowerCentralSeries s = ⊥ :=
        eq_bot_iff.mpr ((Subgroup.lowerCentralSeries_antitone B (by omega)).trans hcB.le)
      rw [hs]
      cases i.val with
      | zero => exact hBs.le
      | succ r => exact inf_le_right.trans hBs.le
  rw [Subgroup.isNilpotent_iff_lowerCentralSeries]
  exact ⟨cA + cB, eq_bot_iff.mpr ((hle_S (cA + cB)).trans hS_bot.le)⟩

/-- Existence, characteristicness, and Fitting's self-centralizer property for the Fitting subgroup
of any polycyclic group `H`. -/
public theorem exists_fittingSubgroup_of_isPolycyclic {H : Type*} [Group H] [Group.IsPolycyclic H] :
    ∃ (F : Subgroup H) (_ : F.Characteristic),
      Group.IsNilpotent F ∧
      (∀ N : Subgroup H, N.Normal → Group.IsNilpotent N → N ≤ F) ∧
      (∀ x : H, (∀ y ∈ F, x * y = y * x) → x ∈ F) := by
  classical
  have : Group.IsVirtuallyPolycyclic H := ⟨⟨⊤, inferInstance,
    (Group.isPolycyclic_congr Subgroup.topEquiv.symm).mp inferInstance⟩⟩
  let P : Subgroup H → Prop := fun N ↦ N.Normal ∧ Group.IsNilpotent N
  obtain ⟨F, ⟨hFn, hFnil⟩, hFmax⟩ := exists_maximal_of_isVirtuallyPolycyclic P
    ⟨⊥, inferInstance, inferInstance⟩
  have hF_dom : ∀ N : Subgroup H, N.Normal → Group.IsNilpotent N → N ≤ F := by
    intro N hNn hNnil
    have heq := hFmax (F ⊔ N) ⟨inferInstance, isNilpotent_sup_of_normal F N⟩ le_sup_left
    exact le_sup_right.trans heq.le
  have hcomap_le : ∀ e : H ≃* H, F.comap e.toMonoidHom ≤ F := fun e ↦ by
    refine hF_dom _ (Subgroup.Normal.comap hFn e.toMonoidHom) ?_
    obtain ⟨c, hc⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries F).mp hFnil
    rw [Subgroup.isNilpotent_iff_lowerCentralSeries]
    refine ⟨c, ?_⟩
    have hmap : ∀ n, ((F.comap e.toMonoidHom).lowerCentralSeries n).map e.toMonoidHom ≤
        F.lowerCentralSeries n := fun n ↦ by
      induction n with
      | zero => rintro _ ⟨x, hx, rfl⟩; exact hx
      | succ n ih =>
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
          Subgroup.commutator_def, MonoidHom.map_closure, Subgroup.closure_le]
        rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        rw [map_commutatorElement]
        exact Subgroup.commutator_mem_commutator (ih ⟨a, ha, rfl⟩) hb
    rw [eq_bot_iff]; intro x hx
    have h1 : e x ∈ F.lowerCentralSeries c := hmap c ⟨x, hx, rfl⟩
    rw [hc, Subgroup.mem_bot] at h1
    rw [Subgroup.mem_bot]
    exact e.injective (h1.trans (map_one e).symm)
  have hFchar : F.Characteristic := Subgroup.characteristic_iff_comap_eq.mpr fun e ↦
    le_antisymm (hcomap_le e) fun x hx ↦ hcomap_le e.symm (by simpa using hx)
  -- Fitting's self-centralizer lemma: C_H(F) ≤ F since H is solvable.
  have hcent : ∀ x : H, (∀ y ∈ F, x * y = y * x) → x ∈ F := by
    let C : Subgroup H := Subgroup.centralizer (F : Set H)
    suffices hCle : C ≤ F by
      intro x hx
      exact hCle (Subgroup.mem_centralizer_iff.mpr fun y hy ↦ (hx y hy).symm)
    by_contra hnot
    have hCnorm : C.Normal := by
      refine ⟨fun x hx g ↦ Subgroup.mem_centralizer_iff.mpr fun y hy ↦ ?_⟩
      have h1 : g⁻¹ * y * g ∈ F := by simpa using hFn.conj_mem y hy g⁻¹
      have h2 := Subgroup.mem_centralizer_iff.mp hx (g⁻¹ * y * g) h1
      calc y * (g * x * g⁻¹) = g * ((g⁻¹ * y * g) * x) * g⁻¹ := by group
        _ = g * (x * (g⁻¹ * y * g)) * g⁻¹ := by rw [h2]
        _ = (g * x * g⁻¹) * y := by group
    have hHsolv : Group.IsSolvable H := Group.IsPolycyclic.isSolvable
    have hCsolv : Group.IsSolvable C := inferInstance
    obtain ⟨n, hn⟩ := hCsolv.solvable
    have hnot0 : ¬ (Subgroup.derivedSeries C 0).map C.subtype ≤ F := by
      have heq : (Subgroup.derivedSeries C 0).map C.subtype = C := by
        ext x; simp [Subgroup.derivedSeries_zero]
      rw [heq]; exact hnot
    have hbdd : ∀ k, ¬ (Subgroup.derivedSeries C k).map C.subtype ≤ F → k ≤ n := by
      intro k hk
      by_contra hgt
      have hbot' : Subgroup.derivedSeries C k = ⊥ :=
        eq_bot_iff.mpr ((Subgroup.derivedSeries_antitone C (by omega)).trans hn.le)
      exact hk (by simp [hbot'])
    let S_idx : Finset ℕ :=
      (Finset.range (n + 1)).filter fun k ↦ ¬ (Subgroup.derivedSeries C k).map C.subtype ≤ F
    have hS_ne : S_idx.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      hnot0⟩⟩
    let k : ℕ := S_idx.max' hS_ne
    have hk_mem : k ∈ S_idx := Finset.max'_mem S_idx hS_ne
    have hk_not : ¬ (Subgroup.derivedSeries C k).map C.subtype ≤ F :=
      (Finset.mem_filter.mp hk_mem).2
    have hk1_le : (Subgroup.derivedSeries C (k + 1)).map C.subtype ≤ F := by
      by_contra hnot1
      have hk1_n : k + 1 ≤ n := hbdd (k + 1) hnot1
      have hk1_mem : k + 1 ∈ S_idx :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot1⟩
      have hle := Finset.le_max' S_idx (k + 1) hk1_mem
      omega
    let A : Subgroup H := (Subgroup.derivedSeries C k).map C.subtype
    have hAnorm : A.Normal := by
      refine ⟨fun x hx g ↦ ?_⟩
      obtain ⟨u, hu, rfl⟩ := hx
      let conjC : C ≃* C :=
        { toFun := fun v ↦ ⟨g * v.val * g⁻¹, hCnorm.conj_mem v.val v.property g⟩
          invFun := fun v ↦ ⟨g⁻¹ * v.val * g, by
            have := hCnorm.conj_mem v.val v.property g⁻¹; simpa using this⟩
          left_inv := fun v ↦ by ext; group
          right_inv := fun v ↦ by ext; group
          map_mul' := fun a b ↦ by ext; simp only [Subgroup.coe_mul]; group }
      have hchar : (Subgroup.derivedSeries C k).Characteristic := inferInstance
      have hfix := Subgroup.Characteristic.fixed hchar conjC
      have hmem : conjC u ∈ Subgroup.derivedSeries C k := by
        change u ∈ (Subgroup.derivedSeries C k).comap conjC.toMonoidHom
        rw [hfix]; exact hu
      exact ⟨conjC u, hmem, rfl⟩
    have hAleC : A ≤ C := by rintro _ ⟨u, _, rfl⟩; exact u.property
    have hAcomm_le : ⁅A, A⁆ ≤ F := by
      rw [Subgroup.commutator_le]
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      have huv : ⁅u, v⁆ ∈ Subgroup.derivedSeries C (k + 1) := by
        rw [Subgroup.derivedSeries_succ]
        exact Subgroup.commutator_mem_commutator hu hv
      exact hk1_le ⟨⁅u, v⁆, huv, rfl⟩
    have hAnil : Group.IsNilpotent A := by
      rw [Subgroup.isNilpotent_iff_lowerCentralSeries]
      refine ⟨2, eq_bot_iff.mpr ?_⟩
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
        Subgroup.lowerCentralSeries_zero, Subgroup.commutator_le]
      intro x hx y hy
      have hxF : x ∈ F := hAcomm_le hx
      have hyC : y ∈ C := hAleC hy
      have hcomm := Subgroup.mem_centralizer_iff.mp hyC x hxF
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact hcomm
    exact hk_not (hF_dom A hAnorm hAnil)
  exact ⟨F, hFchar, hFnil, hF_dom, hcent⟩

end FittingTheory


/-! ### Section 3: Mal'cev's Structure Theorem for Virtually Polycyclic Groups -/

section MalcevStructure

/-- In a nilpotent group `F`, if `Z(F)` is torsion-free then `F` is torsion-free. -/
private theorem torsionFree_of_center_torsionFree {F : Type*} [Group F] [Group.IsNilpotent F]
    (hZ : ∀ z ∈ Subgroup.center F, ∀ k : ℕ, 0 < k → z ^ k = 1 → z = 1) :
    ∀ x : F, ∀ k : ℕ, 0 < k → x ^ k = 1 → x = 1 := by
  -- Prove by induction on n that Z_{n+1}(F) / Z_n(F) is torsion-free!
  have hstep : ∀ n : ℕ, ∀ x ∈ Subgroup.upperCentralSeries F (n + 1),
      ∀ k : ℕ, 0 < k → x ^ k ∈ Subgroup.upperCentralSeries F n →
        x ∈ Subgroup.upperCentralSeries F n := by
    intro n
    induction n with
    | zero =>
      intro x hx k hk hxk
      rw [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot] at hxk ⊢
      have hxZ : x ∈ Subgroup.center F := by
        rw [Subgroup.mem_center_iff]
        intro g
        have hc := (Subgroup.mem_upperCentralSeries_succ_iff.mp hx) g
        rw [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot,
          commutatorElement_eq_one_iff_mul_comm] at hc
        exact hc.symm
      exact hZ x hxZ k hk hxk
    | succ n ih =>
      intro x hx k hk hxk
      rw [Subgroup.mem_upperCentralSeries_succ_iff]
      intro g
      have hcomm_in : ⁅x, g⁆ ∈ Subgroup.upperCentralSeries F (n + 1) :=
        Subgroup.mem_upperCentralSeries_succ_iff.mp hx g
      -- Modulo Z_n(F), ⁅x, g⁆ is central, so ⁅x^k, g⁆ ≡ ⁅x, g⁆^k (mod Z_n(F))!
      have hpow_mod : ⁅x, g⁆ ^ k ∈ Subgroup.upperCentralSeries F n := by
        let Z_n := Subgroup.upperCentralSeries F n
        let π := QuotientGroup.mk' Z_n
        have hcomm_cent : ∀ y ∈ Subgroup.upperCentralSeries F (n + 1),
            ∀ w : F, Commute (π y) (π w) := by
          intro y hy w
          have hc : ⁅y, w⁆ ∈ Z_n := Subgroup.mem_upperCentralSeries_succ_iff.mp hy w
          have h1 : ⁅π y, π w⁆ = 1 := by
            rw [← map_commutatorElement, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
            exact hc
          exact commutatorElement_eq_one_iff_commute.mp h1
        have hpow_comm : ∀ m : ℕ, ⁅π x ^ m, π g⁆ = ⁅π x, π g⁆ ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ', commutatorElement_mul_left_eq_conj_mul, ihm]
            have hc : Commute (π x) (⁅π x, π g⁆ ^ m) :=
              ((hcomm_cent _ hcomm_in x).pow_left m).symm
            calc π x * ⁅π x, π g⁆ ^ m * (π x)⁻¹ * ⁅π x, π g⁆
                = ⁅π x, π g⁆ ^ m * π x * (π x)⁻¹ * ⁅π x, π g⁆ := by rw [← hc.eq]
              _ = ⁅π x, π g⁆ ^ m * ⁅π x, π g⁆ := by group
              _ = ⁅π x, π g⁆ ^ (m + 1) := (pow_succ _ _).symm
        have hxk_comm : ⁅x ^ k, g⁆ ∈ Z_n :=
          Subgroup.mem_upperCentralSeries_succ_iff.mp hxk g
        have h1 : ⁅π x, π g⁆ ^ k = 1 := by
          rw [← hpow_comm k, ← map_pow, ← map_commutatorElement, QuotientGroup.mk'_apply,
            QuotientGroup.eq_one_iff]
          exact hxk_comm
        rw [← map_commutatorElement, ← map_pow, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff] at h1
        exact h1
      exact ih ⁅x, g⁆ hcomm_in k hk hpow_mod
  have htf_n : ∀ n : ℕ, ∀ x ∈ Subgroup.upperCentralSeries F n,
      ∀ k : ℕ, 0 < k → x ^ k = 1 → x = 1 := by
    intro n
    induction n with
    | zero =>
      intro x hx _ _ _
      exact Subgroup.mem_bot.mp (Subgroup.upperCentralSeries_zero (G := F) ▸ hx)
    | succ n ih =>
      intro x hx k hk hxk
      have hxk_mem : x ^ k ∈ Subgroup.upperCentralSeries F n := by
        rw [hxk]; exact (Subgroup.upperCentralSeries F n).one_mem
      exact ih x (hstep n x hx k hk hxk_mem) k hk hxk
  obtain ⟨c, hc⟩ := ‹Group.IsNilpotent F›.nilpotent
  intro x k hk hxk
  exact htf_n c x (hc.symm ▸ Subgroup.mem_top x) k hk hxk

/-- A finitely generated commutative group has finite torsion subgroup. -/
private theorem finite_torsion_of_fg_commGroup {A : Type*} [CommGroup A] [Group.FG A] :
    Finite (CommGroup.torsion A) := by
  classical
  have : Group.IsPolycyclic A := Group.IsPolycyclic.of_commGroup_fg
  have : Group.IsPolycyclic (CommGroup.torsion A) := Group.IsPolycyclic.subgroup _
  have hT_fg : Group.FG (CommGroup.torsion A) := Group.IsPolycyclic.fg
  obtain ⟨_, S, _, hS⟩ := Group.fg_iff'.mp hT_fg
  have hord : ∀ s : S, 0 < orderOf s.val := fun s ↦
    (Submonoid.isOfFinOrder_coe.mp s.val.property).orderOf_pos
  let B : Type _ := ∀ s : S, Fin (orderOf s.val)
  have hB_fin : Finite B := inferInstance
  let f : B → CommGroup.torsion A := fun k ↦ ∏ s : S, s.val ^ (k s).val
  have hf_surj : Function.Surjective f := by
    intro x
    have hx : x ∈ Subgroup.closure (S : Set (CommGroup.torsion A)) := by rw [hS]; trivial
    have hsub : Subgroup.closure (S : Set (CommGroup.torsion A)) ≤
        { carrier := Set.range f
          one_mem' := ⟨fun s ↦ ⟨0, hord s⟩, by simp [f]⟩
          mul_mem' := by
            rintro _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
            refine ⟨fun s ↦ ⟨((k₁ s).val + (k₂ s).val) % orderOf s.val, Nat.mod_lt _ (hord s)⟩, ?_⟩
            simp only [f, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun s _ ↦ ?_
            rw [← pow_add, pow_mod_orderOf]
          inv_mem' := by
            rintro _ ⟨k, rfl⟩
            refine ⟨fun s ↦ ⟨(orderOf s.val -
                (k s).val) % orderOf s.val, Nat.mod_lt _ (hord s)⟩, ?_⟩
            simp only [f, ← Finset.prod_inv_distrib]
            refine Finset.prod_congr rfl fun s _ ↦ ?_
            rw [pow_mod_orderOf]
            have hmul : s.val ^ (orderOf s.val - (k s).val) * s.val ^ (k s).val = 1 := by
              rw [← pow_add, Nat.sub_add_cancel (le_of_lt (k s).isLt), pow_orderOf_eq_one]
            exact eq_inv_of_mul_eq_one_left hmul } := by
      rw [Subgroup.closure_le]
      intro s hs
      refine ⟨fun t ↦ if t = ⟨s, hs⟩ then ⟨1 % orderOf t.val, Nat.mod_lt _ (hord t)⟩
        else ⟨0, hord t⟩, ?_⟩
      simp only [f]
      rw [Finset.prod_eq_single ⟨s, hs⟩]
      · simp [pow_mod_orderOf]
      · intro t _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    exact hsub hx
  exact Finite.of_surjective f hf_surj

/-- If `H` is a solvable group acting on a finitely generated abelian group `A` via
`α : H →* MulAut A`, there exists a finite-index normal subgroup `K ◁ H` whose commutator subgroup
`commutator K` acts with a finite central series on `A`. -/
private theorem exists_finiteIndex_unipotent_action_on_fg_commGroup {H A : Type*} [Group H]
    [Group.IsSolvable H] [CommGroup A] [Group.FG A] (α : H →* MulAut A) :
    ∃ (K : Subgroup H) (_ : K.Normal), K.FiniteIndex ∧
      ∃ (r : ℕ) (B : Fin (r + 1) → Subgroup A),
        B 0 = ⊥ ∧ B (Fin.last r) = ⊤ ∧ (∀ j : Fin r, B j.castSucc ≤ B j.succ) ∧
        ∀ g ∈ commutator K, ∀ j : Fin r, ∀ a ∈ B j.succ, a⁻¹ * α g.val a ∈ B j.castSucc := by
  let T : Subgroup A := CommGroup.torsion A
  have hT_fin : Finite T := finite_torsion_of_fg_commGroup
  have hT_char : T.Characteristic := Subgroup.characteristic_iff_comap_eq.mpr fun e ↦ by
    ext a
    simp only [T, Subgroup.mem_comap, CommGroup.mem_torsion]
    exact ⟨fun h ↦ by simpa using e.symm.toMonoidHom.isOfFinOrder h,
      fun h ↦ e.toMonoidHom.isOfFinOrder h⟩
  let αT : H →* MulAut T :=
    { toFun := fun h ↦
        { toFun := fun t ↦ ⟨α h t.val, by
            have := Subgroup.Characteristic.fixed hT_char (α h)⁻¹
            change (α h) t.val ∈ T
            have h1 : (α h)⁻¹ ((α h) t.val) ∈ T := by simp [t.property]
            exact (congrArg (fun S : Subgroup A ↦ (α h) t.val ∈ S) this).mp h1⟩
          invFun := fun t ↦ ⟨(α h)⁻¹ t.val, by
            have := Subgroup.Characteristic.fixed hT_char (α h)
            have h1 : (α h) ((α h)⁻¹ t.val) ∈ T := by simp [t.property]
            exact (congrArg (fun S : Subgroup A ↦ (α h)⁻¹ t.val ∈ S) this).mp h1⟩
          left_inv := fun t ↦ by ext; simp
          right_inv := fun t ↦ by ext; simp
          map_mul' := fun a b ↦ by ext; simp }
      map_one' := by ext t; simp
      map_mul' := fun h₁ h₂ ↦ by ext t; simp }
  have hAutT_fin : Finite (MulAut T) :=
    Finite.of_injective (fun e ↦ e.toEquiv) fun _ _ h ↦ MulEquiv.ext (Equiv.congr_fun h)
  let K₁ : Subgroup H := αT.ker
  have hK₁_fi : K₁.FiniteIndex := by
    have : Finite (H ⧸ K₁) :=
      Finite.of_injective (QuotientGroup.kerLift αT) (QuotientGroup.kerLift_injective αT)
    exact Subgroup.finiteIndex_of_finite_quotient
  let Q := Additive (A ⧸ T)
  have hQ_fg_grp : Group.FG (A ⧸ T) := Group.fg_of_surjective (QuotientGroup.mk'_surjective T)
  have hQ_fin_mod : Module.Finite ℤ Q := by
    classical
    obtain ⟨_, S, _, hS⟩ := Group.fg_iff'.mp hQ_fg_grp
    refine Module.finite_def.mpr ⟨S.image Additive.ofMul, eq_top_iff.mpr fun x _ ↦ ?_⟩
    have hy : Additive.toMul x ∈ Subgroup.closure (S : Set (A ⧸ T)) := by rw [hS]; trivial
    let sp : Submodule ℤ Q := Submodule.span ℤ (↑(S.image Additive.ofMul) : Set Q)
    let emb : Subgroup (A ⧸ T) :=
      { carrier := {z : A ⧸ T | Additive.ofMul z ∈ sp}
        one_mem' := by change Additive.ofMul (1 : A ⧸ T) ∈ sp; exact sp.zero_mem
        mul_mem' := fun {a b} ha hb ↦ by
          change Additive.ofMul (a * b) ∈ sp
          rw [ofMul_mul]; exact sp.add_mem ha hb
        inv_mem' := fun {a} ha ↦ by
          change Additive.ofMul a⁻¹ ∈ sp
          rw [ofMul_inv]; exact sp.neg_mem ha }
    have hle : Subgroup.closure (S : Set (A ⧸ T)) ≤ emb := by
      rw [Subgroup.closure_le]; intro s hs
      exact Submodule.subset_span (R := ℤ) (M := Q)
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, hs, rfl⟩))
    exact hle hy
  have hQ_tf : Module.IsTorsionFree ℤ Q := by
    refine (Module.isTorsionFree_iff_smul_eq_zero (R := ℤ) (M := Q)).mpr fun r x hx ↦ ?_
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (s := T) (Additive.toMul x)
      have hpow : (QuotientGroup.mk a : A ⧸ T) ^ r = 1 := by
        rw [ha]; change Additive.toMul (r • x) = 1; rw [hx]; rfl
      have har : a ^ r ∈ T := by
        rw [← QuotientGroup.mk_zpow, QuotientGroup.eq_one_iff] at hpow; exact hpow
      have haT : a ∈ T := by
        rw [CommGroup.mem_torsion] at har ⊢
        obtain ⟨m, hm_pos, hm_eq⟩ := isOfFinOrder_iff_pow_eq_one.mp har
        refine isOfFinOrder_iff_pow_eq_one.mpr
          ⟨r.natAbs * m, Nat.mul_pos (Int.natAbs_pos.mpr hr) hm_pos, ?_⟩
        have h1 : (a ^ r) ^ (m : ℤ) = 1 := by rw [zpow_natCast]; exact hm_eq
        rw [← zpow_mul] at h1
        rcases Int.natAbs_eq r with hrp | hrn
        · rw [← zpow_natCast, Nat.cast_mul, ← hrp]; exact h1
        · have hneg : a ^ (-(r * (m : ℤ))) = 1 := by rw [zpow_neg, h1, inv_one]
          rw [← zpow_natCast, Nat.cast_mul]
          have heq : (r.natAbs : ℤ) * (m : ℤ) = -(r * (m : ℤ)) := by
            have : (r.natAbs : ℤ) = -r := by omega
            rw [this]; ring
          rw [heq]; exact hneg
      have hq1 : Additive.toMul x = 1 := by
        rw [← ha, QuotientGroup.eq_one_iff]; exact haT
      exact Additive.toMul.injective hq1
  have hQ_free : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
  let bQ := Module.Free.chooseBasis ℤ Q
  let ι := Module.Free.ChooseBasisIndex ℤ Q
  have : Fintype ι := Module.Free.ChooseBasisIndex.fintype ℤ Q
  let V := ι → ℂ
  let embV : Q →+ V :=
    { toFun := fun x i ↦ (bQ.repr x i : ℂ)
      map_zero' := funext fun i ↦ by simp; rfl
      map_add' := fun x y ↦ funext fun i ↦ by simp; rfl }
  have hembV_inj : Function.Injective embV := by
    intro x y h
    apply bQ.repr.injective
    ext i
    exact Int.cast_injective (congrFun h i)
  let αQ : H →* (Q ≃ₗ[ℤ] Q) :=
    { toFun := fun h ↦
        let f : A →* A ⧸ T := (QuotientGroup.mk' T).comp (α h).toMonoidHom
        let finv : A →* A ⧸ T := (QuotientGroup.mk' T).comp (α h)⁻¹.toMonoidHom
        have hf : T ≤ f.ker := fun t ht ↦ by
          change QuotientGroup.mk' T (α h t) = 1
          rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
          exact (αT h ⟨t, ht⟩).property
        have hfinv : T ≤ finv.ker := fun t ht ↦ by
          change QuotientGroup.mk' T ((α h)⁻¹ t) = 1
          rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
          exact ((αT h)⁻¹ ⟨t, ht⟩).property
        let eqMul : (A ⧸ T) ≃* (A ⧸ T) :=
          { toFun := QuotientGroup.lift T f hf
            invFun := QuotientGroup.lift T finv hfinv
            left_inv := fun q ↦ by
              obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
              change QuotientGroup.mk ((α h)⁻¹ (α h a)) = QuotientGroup.mk a; simp
            right_inv := fun q ↦ by
              obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
              change QuotientGroup.mk (α h ((α h)⁻¹ a)) = QuotientGroup.mk a; simp
            map_mul' := fun x y ↦ map_mul _ x y }
        AddEquiv.toIntLinearEquiv
          { toFun := fun x ↦ Additive.ofMul (eqMul (Additive.toMul x))
            invFun := fun x ↦ Additive.ofMul (eqMul.symm (Additive.toMul x))
            left_inv := fun x ↦ by simp
            right_inv := fun x ↦ by simp
            map_add' := fun x y ↦ by
              change Additive.ofMul (eqMul (Additive.toMul x * Additive.toMul y)) = _
              rw [map_mul]; rfl }
      map_one' := by
        ext x; obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (s := T) (Additive.toMul x)
        apply Additive.toMul.injective; simp [← ha]
      map_mul' := fun h₁ h₂ ↦ by
        ext x; obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (s := T) (Additive.toMul x)
        apply Additive.toMul.injective; simp [← ha] }
  let extendToV : (Q →ₗ[ℤ] Q) →ₗ[ℤ] (V →ₗ[ℂ] V) :=
    { toFun := fun L ↦
        { toFun := fun v i ↦ ∑ j : ι, (bQ.repr (L (bQ j)) i : ℂ) * v j
          map_add' := fun v w ↦ funext fun i ↦ by
            change ∑ j : ι, (bQ.repr (L (bQ j)) i : ℂ) * (v j + w j) =
              (∑ j : ι, (bQ.repr (L (bQ j)) i : ℂ) * v j) +
              (∑ j : ι, (bQ.repr (L (bQ j)) i : ℂ) * w j)
            simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c v ↦ funext fun i ↦ by
            change ∑ j : ι, (bQ.repr (L (bQ j)) i : ℂ) * (c * v j) =
              c * ∑ j : ι, (bQ.repr (L (bQ j)) i : ℂ) * v j
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring }
      map_add' := fun L₁ L₂ ↦ LinearMap.ext fun v ↦ funext fun i ↦ by
        change ∑ j : ι, (bQ.repr (L₁ (bQ j) + L₂ (bQ j)) i : ℂ) * v j =
          (∑ j : ι, (bQ.repr (L₁ (bQ j)) i : ℂ) * v j) +
          (∑ j : ι, (bQ.repr (L₂ (bQ j)) i : ℂ) * v j)
        simp [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c L ↦ LinearMap.ext fun v ↦ funext fun i ↦ by
        change ∑ j : ι, (bQ.repr ((c • L) (bQ j)) i : ℂ) * v j =
          c • ∑ j : ι, (bQ.repr (L (bQ j)) i : ℂ) * v j
        rw [show c • ∑ j : ι, (bQ.repr (L (bQ j)) i : ℂ) * v j =
            (c : ℂ) * ∑ j : ι, (bQ.repr (L (bQ j)) i : ℂ) * v j from zsmul_eq_mul _ _,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by
          rw [LinearMap.smul_apply, map_zsmul, FunLike.coe_smul, Pi.smul_apply, zsmul_eq_mul,
            Int.cast_mul, Int.cast_id]; ring }
  have hextend_emb : ∀ (L : Q →ₗ[ℤ] Q) (x : Q), extendToV L (embV x) = embV (L x) := by
    intro L x
    funext i
    have hx : x = ∑ j : ι, bQ.repr x j • bQ j := (bQ.sum_repr x).symm
    conv_rhs => rw [hx, map_sum]
    change ∑ j : ι, (bQ.repr (L (bQ j)) i : ℂ) * (bQ.repr x j : ℂ) =
      ((bQ.repr (∑ j : ι, L (bQ.repr x j • bQ j))) i : ℂ)
    rw [map_sum]
    change _ =
      ((FunLike.evalAddMonoidHom (ι →₀ ℤ) i (∑ j : ι, bQ.repr (L (bQ.repr x j • bQ j))) : ℤ) : ℂ)
    rw [map_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (bQ.repr (L (bQ j)) i : ℂ) * (bQ.repr x j : ℂ) =
      ((bQ.repr (L (bQ.repr x j • bQ j)) i : ℤ) : ℂ)
    rw [map_zsmul, map_zsmul, FunLike.coe_smul, Pi.smul_apply, zsmul_eq_mul, Int.cast_mul,
      Int.cast_id, mul_comm]
  have hbasis : ∀ k : ι, embV (bQ k) = Pi.single k (1 : ℂ) := by
    intro k; funext i
    by_cases hik : i = k
    · subst hik; simp [embV, bQ.repr_self]
    · change (bQ.repr (bQ k) i : ℂ) = Pi.single (M := fun _ : ι ↦ ℂ) k (1 : ℂ) i
      rw [bQ.repr_self, Finsupp.single_eq_of_ne hik, Pi.single_eq_of_ne hik, Int.cast_zero]
  have hextend_comp : ∀ (L₁ L₂ : Q →ₗ[ℤ] Q),
      extendToV (L₁ ∘ₗ L₂) = extendToV L₁ ∘ₗ extendToV L₂ := by
    intro L₁ L₂
    refine LinearMap.ext fun v ↦ ?_
    have hv : v = ∑ k : ι, v k • Pi.single k (1 : ℂ) := funext fun j ↦ by
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_smul, ← hbasis k, LinearMap.comp_apply, hextend_emb, hextend_emb, hextend_emb]
    rfl
  have hextend_id : extendToV LinearMap.id = LinearMap.id := by
    refine LinearMap.ext fun v ↦ ?_
    have hv : v = ∑ k : ι, v k • Pi.single k (1 : ℂ) := funext fun j ↦ by
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    simp only [LinearMap.id_apply, map_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hbasis k, hextend_emb]; rfl
  let ρV : H →* (V ≃ₗ[ℂ] V) :=
    { toFun := fun h ↦
        { toFun := extendToV (αQ h).toLinearMap
          invFun := extendToV (αQ h⁻¹).toLinearMap
          left_inv := fun v ↦ by
            have hcomp : (αQ h⁻¹).toLinearMap ∘ₗ (αQ h).toLinearMap = LinearMap.id := by
              ext x; change (αQ h⁻¹ * αQ h) x = x
              rw [← map_mul, inv_mul_cancel, map_one]; rfl
            exact congrArg (fun M : V →ₗ[ℂ] V ↦ M v)
              ((hextend_comp _ _).symm.trans (by rw [hcomp, hextend_id]))
          right_inv := fun v ↦ by
            have hcomp : (αQ h).toLinearMap ∘ₗ (αQ h⁻¹).toLinearMap = LinearMap.id := by
              ext x; change (αQ h * αQ h⁻¹) x = x
              rw [← map_mul, mul_inv_cancel, map_one]; rfl
            exact congrArg (fun M : V →ₗ[ℂ] V ↦ M v)
              ((hextend_comp _ _).symm.trans (by rw [hcomp, hextend_id]))
          map_add' := fun v w ↦ map_add _ v w
          map_smul' := fun c v ↦ map_smul _ c v }
      map_one' := LinearEquiv.ext fun v ↦ by
        change extendToV (αQ 1).toLinearMap v = v
        rw [map_one]
        exact congrArg (fun M : V →ₗ[ℂ] V ↦ M v) hextend_id
      map_mul' := fun h₁ h₂ ↦ LinearEquiv.ext fun v ↦ by
        change extendToV (αQ (h₁ * h₂)).toLinearMap v =
          extendToV (αQ h₁).toLinearMap (extendToV (αQ h₂).toLinearMap v)
        rw [map_mul]
        exact congrArg (fun M : V →ₗ[ℂ] V ↦ M v)
          (hextend_comp (αQ h₁).toLinearMap (αQ h₂).toLinearMap) }
  have hρV_solv : Group.IsSolvable ρV.range :=
    Group.isSolvable_of_surjective ρV.rangeRestrict_surjective
  obtain ⟨Δ, hΔle, _, hΔfi, hΔtri⟩ :=
    malcev_linear_solvable_exists_triangularizable (Module.finrank ℂ V) rfl ρV.range hρV_solv
  let K₂ : Subgroup H := Δ.comap ρV
  have hK₂_fi : K₂.FiniteIndex := by
    have : (Δ.subgroupOf ρV.range).FiniteIndex := hΔfi
    have : Finite (ρV.range ⧸ Δ.subgroupOf ρV.range) := Subgroup.finite_quotient_of_finiteIndex
    let ψ : H ⧸ K₂ → ρV.range ⧸ Δ.subgroupOf ρV.range :=
      Quotient.lift (fun h : H ↦ QuotientGroup.mk (ρV.rangeRestrict h)) fun a b hab ↦ by
        have hmem : ρV (a⁻¹ * b) ∈ Δ := QuotientGroup.leftRel_apply.mp hab
        refine QuotientGroup.eq.mpr ?_
        change ((ρV.rangeRestrict a)⁻¹ * ρV.rangeRestrict b).val ∈ Δ
        simpa [map_mul, map_inv] using hmem
    have hψ : Function.Injective ψ := fun q₁ q₂ h ↦ by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₂
      change (QuotientGroup.mk (ρV.rangeRestrict a) : ρV.range ⧸ Δ.subgroupOf ρV.range) =
        QuotientGroup.mk (ρV.rangeRestrict b) at h
      have hmem : (ρV.rangeRestrict a)⁻¹ * ρV.rangeRestrict b ∈ Δ.subgroupOf ρV.range :=
        QuotientGroup.eq.mp h
      refine QuotientGroup.eq.mpr ?_
      change ρV (a⁻¹ * b) ∈ Δ
      have hmem' : ((ρV.rangeRestrict a)⁻¹ * ρV.rangeRestrict b).val ∈ Δ := hmem
      simpa [map_mul, map_inv] using hmem'
    have : Finite (H ⧸ K₂) := Finite.of_injective ψ hψ
    exact Subgroup.finiteIndex_of_finite_quotient
  have hK12_fi : (K₁ ⊓ K₂).FiniteIndex := inferInstance
  obtain ⟨K, hKn, hKfi, hKle⟩ := exists_normal_finiteIndex_le hK12_fi
  obtain ⟨m, W, hW0, hWtop, hWmono, hWinv, hWsc⟩ := isTriangularizable_iff.mp hΔtri
  let πA : A →* A ⧸ T := QuotientGroup.mk' T
  let B : Fin (m + 2) → Subgroup A := fun j ↦
    Fin.cases ⊥ (fun i : Fin (m + 1) ↦
      { carrier := {a : A | embV (Additive.ofMul (πA a)) ∈ W i}
        one_mem' := by simp [map_one]
        mul_mem' := fun {a b} ha hb ↦ by
          change embV (Additive.ofMul (πA a * πA b)) ∈ W i
          rw [ofMul_mul, map_add]; exact (W i).add_mem ha hb
        inv_mem' := fun {a} ha ↦ by
          change embV (Additive.ofMul (πA a)⁻¹) ∈ W i
          rw [ofMul_inv, map_neg]; exact (W i).neg_mem ha }) j
  refine ⟨K, hKn, hKfi, m + 1, B, rfl, ?_, ?_, ?_⟩
  · ext a
    simp only [Subgroup.mem_top, iff_true]
    change embV (Additive.ofMul (πA a)) ∈ W (Fin.last m)
    rw [hWtop]; trivial
  · intro j
    refine Fin.cases bot_le (fun i a ha ↦ hWmono i ha) j
  · have hcomm_unip : ∀ g ∈ commutator K, ∀ i : Fin m, ∀ v ∈ W i.succ,
        ρV g.val v - v ∈ W i.castSucc := by
      intro g hg i
      let U : Subgroup K :=
        { carrier := {k : K | ∀ v ∈ W i.succ, ρV k.val v - v ∈ W i.castSucc}
          one_mem' := fun v _ ↦ by simp
          mul_mem' := fun {k₁ k₂} hk₁ hk₂ v hv ↦ by
            have h1 := hk₂ v hv
            have h2 := hk₁ (ρV k₂.val v) (hWinv (ρV k₂.val) (hKle k₂.property).2 i.succ v hv)
            have heq : ρV (k₁ * k₂).val v - v =
                (ρV k₁.val (ρV k₂.val v) - ρV k₂.val v) + (ρV k₂.val v - v) := by
              rw [Subgroup.coe_mul, map_mul]; change ρV k₁.val (ρV k₂.val v) - v = _; abel
            rw [heq]; exact (W i.castSucc).add_mem h2 h1
          inv_mem' := fun {k} hk v hv ↦ by
            have hinv_v : ρV k⁻¹.val v ∈ W i.succ :=
                hWinv (ρV k⁻¹.val) (hKle k⁻¹.property).2 i.succ v hv
            have h1 := hk (ρV k⁻¹.val v) hinv_v
            have h2 : ρV k.val (ρV k⁻¹.val v) = v := by
              change (ρV k.val * ρV k⁻¹.val) v = v
              rw [← map_mul, show k.val * k⁻¹.val = 1 from mul_inv_cancel k.val, map_one]; rfl
            rw [h2] at h1
            have heq : ρV k⁻¹.val v - v = -(v - ρV k⁻¹.val v) := by abel
            rw [heq]; exact (W i.castSucc).neg_mem h1 }
      have hcomm_le : commutator K ≤ U := by
        rw [commutator_eq_closure, Subgroup.closure_le]
        rintro _ ⟨k₁, k₂, rfl⟩ v hv
        obtain ⟨c₁, hc₁⟩ := hWsc (ρV k₁.val) (hKle k₁.property).2 i
        obtain ⟨c₂, hc₂⟩ := hWsc (ρV k₂.val) (hKle k₂.property).2 i
        obtain ⟨d₁, hd₁⟩ := hWsc (ρV k₁⁻¹.val) (hKle k₁⁻¹.property).2 i
        obtain ⟨d₂, hd₂⟩ := hWsc (ρV k₂⁻¹.val) (hKle k₂⁻¹.property).2 i
        have hstep_mod : ∀ (a : K) (c : ℂ), (∀ u ∈ W i.succ, ρV a.val u - c • u ∈ W i.castSucc) →
            ∀ u ∈ W i.succ, ∀ w : V, u - w ∈ W i.castSucc →
              ρV a.val u - c • w ∈ W i.castSucc := by
          intro a c ha u hu w huw
          have h1 := ha u hu
          have h2 : c • (u - w) ∈ W i.castSucc := (W i.castSucc).smul_mem c huw
          have heq : ρV a.val u - c • w = (ρV a.val u - c • u) + c • (u - w) := by
            rw [smul_sub]; abel
          rw [heq]; exact (W i.castSucc).add_mem h1 h2
        have hcd1 : (c₁ * d₁) • v - v ∈ W i.castSucc := by
          have h1 := hd₁ v hv
          have h2 := hstep_mod k₁ c₁ hc₁ (ρV k₁⁻¹.val v)
            (hWinv _ (hKle k₁⁻¹.property).2 i.succ v hv) (d₁ • v) h1
          have hkk : ρV k₁.val (ρV k₁⁻¹.val v) = v := by
            change (ρV k₁.val * ρV k₁⁻¹.val) v = v
            rw [← map_mul, show k₁.val * k₁⁻¹.val = 1 from mul_inv_cancel k₁.val, map_one]; rfl
          rw [hkk, smul_smul] at h2
          simpa [neg_sub] using (W i.castSucc).neg_mem h2
        have hcd2 : (c₂ * d₂) • v - v ∈ W i.castSucc := by
          have h1 := hd₂ v hv
          have h2 := hstep_mod k₂ c₂ hc₂ (ρV k₂⁻¹.val v)
            (hWinv _ (hKle k₂⁻¹.property).2 i.succ v hv) (d₂ • v) h1
          have hkk : ρV k₂.val (ρV k₂⁻¹.val v) = v := by
            change (ρV k₂.val * ρV k₂⁻¹.val) v = v
            rw [← map_mul, show k₂.val * k₂⁻¹.val = 1 from mul_inv_cancel k₂.val, map_one]; rfl
          rw [hkk, smul_smul] at h2
          simpa [neg_sub] using (W i.castSucc).neg_mem h2
        have hv1 := hd₂ v hv
        have hv2 := hstep_mod k₁⁻¹ d₁ hd₁ (ρV k₂⁻¹.val v)
          (hWinv _ (hKle k₂⁻¹.property).2 i.succ v hv) (d₂ • v) hv1
        have hv3 := hstep_mod k₂ c₂ hc₂ (ρV k₁⁻¹.val (ρV k₂⁻¹.val v))
          (hWinv _ (hKle k₁⁻¹.property).2 i.succ _ (hWinv _ (hKle k₂⁻¹.property).2 i.succ v hv))
          (d₁ • d₂ • v) hv2
        have hv4 := hstep_mod k₁ c₁ hc₁ (ρV k₂.val (ρV k₁⁻¹.val (ρV k₂⁻¹.val v)))
          (hWinv _ (hKle k₂.property).2 i.succ _
            (hWinv _ (hKle k₁⁻¹.property).2 i.succ _ (hWinv _ (hKle k₂⁻¹.property).2 i.succ v hv)))
          (c₂ • d₁ • d₂ • v) hv3
        have hval : ρV ⁅k₁, k₂⁆.val v = ρV k₁.val (ρV k₂.val (ρV k₁⁻¹.val (ρV k₂⁻¹.val v))) := by
          rw [commutatorElement_def]; simp only [Subgroup.coe_mul, map_mul]; rfl
        rw [hval]
        have hsc_diff : c₁ • c₂ • d₁ • d₂ • v - v ∈ W i.castSucc := by
          have h1 : (c₁ * d₁) • ((c₂ * d₂) • v - v) ∈ W i.castSucc :=
            (W i.castSucc).smul_mem (c₁ * d₁) hcd2
          have heq : c₁ • c₂ • d₁ • d₂ • v - v =
              (c₁ * d₁) • ((c₂ * d₂) • v - v) + ((c₁ * d₁) • v - v) := by
            rw [smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
            have hmul : c₁ * c₂ * d₁ * d₂ = c₁ * d₁ * (c₂ * d₂) := by ring
            rw [hmul]; abel
          rw [heq]; exact (W i.castSucc).add_mem h1 hcd1
        have heq_tot : ρV k₁.val (ρV k₂.val (ρV k₁⁻¹.val (ρV k₂⁻¹.val v))) - v =
            (ρV k₁.val (ρV k₂.val (ρV k₁⁻¹.val (ρV k₂⁻¹.val v))) - c₁ • c₂ • d₁ • d₂ • v) +
              (c₁ • c₂ • d₁ • d₂ • v - v) := by abel
        rw [heq_tot]; exact (W i.castSucc).add_mem hv4 hsc_diff
      exact hcomm_le hg
    intro g hg j
    refine Fin.cases ?_ ?_ j
    · intro a ha
      have ha0 : embV (Additive.ofMul (πA a)) = 0 := by
        have : embV (Additive.ofMul (πA a)) ∈ W 0 := ha
        rwa [hW0, Submodule.mem_bot] at this
      have haT : a ∈ T := by
        have h1 : Additive.ofMul (πA a) = 0 := hembV_inj (ha0.trans (map_zero embV).symm)
        have h2 : πA a = 1 := Additive.ofMul.injective h1
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h2
        exact h2
      have hfix : α g.val a = a := by
        have hgK₁ : g.val ∈ K₁ := (hKle g.property).1
        exact congrArg Subtype.val (MulEquiv.congr_fun hgK₁ ⟨a, haT⟩)
      change a⁻¹ * α g.val a ∈ (⊥ : Subgroup A)
      rw [hfix, inv_mul_cancel]; exact Subgroup.one_mem _
    · -- j = i.succ: use hcomm_unip!
      intro i a ha
      have h1 : ρV g.val (embV (Additive.ofMul (πA a))) - embV (Additive.ofMul (πA a)) ∈
          W i.castSucc :=
        hcomm_unip g hg i (embV (Additive.ofMul (πA a))) ha
      have h2 : ρV g.val (embV (Additive.ofMul (πA a))) =
          embV (Additive.ofMul (πA (α g.val a))) := by
        change extendToV (αQ g.val).toLinearMap (embV (Additive.ofMul (πA a))) = _
        rw [hextend_emb]
        congr 1
      change embV (Additive.ofMul (πA (a⁻¹ * α g.val a))) ∈ W i.castSucc
      have h3 : embV (Additive.ofMul (πA (a⁻¹ * α g.val a))) =
          embV (Additive.ofMul (πA (α g.val a))) - embV (Additive.ofMul (πA a)) := by
        rw [map_mul, map_inv, ofMul_mul, ofMul_inv, map_add, map_neg]; abel
      rw [h3, ← h2]
      exact h1

/-- **Mal'cev's Structure Theorem for Virtually Polycyclic Groups**:
Every virtually polycyclic group `G` with no nontrivial finite normal subgroups admits finite-index
normal subgroups `H ◁ G` and `F ◁ G` (`F ≤ H`) such that `F` is torsion-free f.g. nilpotent,
`C_H(F) ≤ F`, `[H, H] ≤ F`, and `H / F` is torsion-free f.g. abelian. -/
public theorem exists_malcev_nilpotent_by_abelian_of_isVirtuallyPolycyclic
    {G : Type*} [Group G] [Group.IsVirtuallyPolycyclic G]
    (hnoFin : ∀ K : Subgroup G, K.Normal → Finite K → K = ⊥) :
    ∃ (H F : Subgroup G) (_ : H.Normal) (_ : F.Normal),
      H.FiniteIndex ∧ Group.IsPolycyclic H ∧ F ≤ H ∧
      Group.FG F ∧ Group.IsNilpotent F ∧
      (∀ x : F, ∀ k : ℕ, 0 < k → x ^ k = 1 → x = 1) ∧
      (∀ x ∈ H, (∀ y ∈ F, x * y = y * x) → x ∈ F) ∧
      commutator H ≤ F.subgroupOf H ∧
      (∀ q : H ⧸ F.subgroupOf H, ∀ k : ℕ, 0 < k → q ^ k = 1 → q = 1) ∧
      (∀ K : Subgroup G, K.Normal → K ≤ H → Group.IsNilpotent K → K ≤ F) := by
  -- Step 1: Take a finite-index normal polycyclic subgroup H₀ ◁ G.
  obtain ⟨H_raw, hHraw_fi, hHraw_poly⟩ :=
    Group.IsVirtuallyPolycyclic.exists_finiteIndex_isPolycyclic (G := G)
  have : H_raw.FiniteIndex := hHraw_fi
  have : Group.IsPolycyclic H_raw := hHraw_poly
  let H₀ : Subgroup G := H_raw.normalCore
  have hH₀_n : H₀.Normal := inferInstance
  have hH₀_fi : H₀.FiniteIndex := Subgroup.finiteIndex_normalCore H_raw
  have hH₀_poly : Group.IsPolycyclic H₀ := by
    have : Group.IsPolycyclic (H₀.subgroupOf H_raw) := Group.IsPolycyclic.subgroup _
    let e : H₀.subgroupOf H_raw ≃* H₀ :=
      Subgroup.subgroupOfEquivOfLe (Subgroup.normalCore_le H_raw)
    exact (Group.isPolycyclic_congr e).mp inferInstance
  have hH₀_solv : Group.IsSolvable H₀ := Group.IsPolycyclic.isSolvable
  -- Step 2: Apply Mal'cev's linear theorem to every derived factor D_i / D_{i+1} of H₀!
  obtain ⟨s, hs⟩ := hH₀_solv.solvable
  -- For each i : Fin s, H₀ acts by conjugation on A_i := D_i / D_{i+1} (f.g. abelian).
  have hstep_factor : ∀ i : Fin s,
      ∃ (K : Subgroup H₀) (_ : K.Normal), K.FiniteIndex ∧
        ∃ (r : ℕ) (B : Fin (r + 1) → Subgroup H₀),
          B 0 = Subgroup.derivedSeries H₀ (i.val + 1) ∧
          B (Fin.last r) = Subgroup.derivedSeries H₀ i.val ∧
          (∀ j : Fin r, B j.castSucc ≤ B j.succ) ∧
          (∀ g ∈ commutator K, ∀ j : Fin r, ∀ x ∈ B j.succ, ⁅x, g.val⁆ ∈ B j.castSucc) := by
    intro i
    let D₀ : Subgroup H₀ := Subgroup.derivedSeries H₀ i.val
    let D₁ : Subgroup H₀ := Subgroup.derivedSeries H₀ (i.val + 1)
    let D₁_in : Subgroup D₀ := D₁.subgroupOf D₀
    have hD₁le : D₁ ≤ D₀ := Subgroup.derivedSeries_antitone H₀ (Nat.le_succ i.val)
    have hD₁_norm : D₁_in.Normal := Subgroup.normal_subgroupOf
    let A := D₀ ⧸ D₁_in
    have hA_comm : ∀ x y : A, x * y = y * x := by
      intro x y
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      rw [← commutatorElement_eq_one_iff_mul_comm]
      change QuotientGroup.mk ⁅a, b⁆ = (1 : A)
      rw [QuotientGroup.eq_one_iff]
      change ⁅a.val, b.val⁆ ∈ Subgroup.derivedSeries H₀ (i.val + 1)
      rw [Subgroup.derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator a.property b.property
    let commA : CommGroup A := { (inferInstance : Group A) with mul_comm := hA_comm }
    have hD₀_poly : Group.IsPolycyclic D₀ := Group.IsPolycyclic.subgroup D₀
    have hA_fg : Group.FG A :=
      Group.fg_of_surjective (G := D₀) (QuotientGroup.mk'_surjective D₁_in)
    have hD₀_n : D₀.Normal := inferInstance
    have hD₁_n : D₁.Normal := inferInstance
    let conjD : H₀ → D₀ →* D₀ := fun h ↦
      { toFun := fun x ↦ ⟨h * x.val * h⁻¹, hD₀_n.conj_mem x.val x.property h⟩
        map_one' := Subtype.ext (by change h * 1 * h⁻¹ = 1; group)
        map_mul' := fun a b ↦ Subtype.ext (by
          change h * (a.val * b.val) * h⁻¹ = (h * a.val * h⁻¹) * (h * b.val * h⁻¹); group) }
    have hconjD_ker : ∀ h : H₀,
        D₁_in ≤ ((QuotientGroup.mk' D₁_in).comp (conjD h)).ker := fun h x hx ↦ by
      change QuotientGroup.mk' D₁_in (conjD h x) = 1
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hD₁_n.conj_mem x.val hx h
    let α : H₀ →* MulAut A :=
      { toFun := fun h ↦
          { toFun := QuotientGroup.lift D₁_in
              ((QuotientGroup.mk' D₁_in).comp (conjD h)) (hconjD_ker h)
            invFun := QuotientGroup.lift D₁_in
              ((QuotientGroup.mk' D₁_in).comp (conjD h⁻¹)) (hconjD_ker h⁻¹)
            left_inv := fun q ↦ by
              obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
              change QuotientGroup.mk (conjD h⁻¹ (conjD h x)) = QuotientGroup.mk x
              refine congrArg QuotientGroup.mk (Subtype.ext ?_)
              change h⁻¹ * (h * x.val * h⁻¹) * (h⁻¹)⁻¹ = x.val; group
            right_inv := fun q ↦ by
              obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
              change QuotientGroup.mk (conjD h (conjD h⁻¹ x)) = QuotientGroup.mk x
              refine congrArg QuotientGroup.mk (Subtype.ext ?_)
              change h * (h⁻¹ * x.val * (h⁻¹)⁻¹) * h⁻¹ = x.val; group
            map_mul' := fun a b ↦ map_mul _ a b }
        map_one' := MulEquiv.ext fun q ↦ by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
          change QuotientGroup.mk (conjD 1 x) = QuotientGroup.mk x
          refine congrArg QuotientGroup.mk (Subtype.ext ?_)
          change 1 * x.val * 1⁻¹ = x.val; group
        map_mul' := fun h₁ h₂ ↦ MulEquiv.ext fun q ↦ by
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
          change QuotientGroup.mk (conjD (h₁ * h₂) x) =
            QuotientGroup.mk (conjD h₁ (conjD h₂ x))
          refine congrArg QuotientGroup.mk (Subtype.ext ?_)
          change (h₁ * h₂) * x.val * (h₁ * h₂)⁻¹ = h₁ * (h₂ * x.val * h₂⁻¹) * h₁⁻¹; group }
    obtain ⟨K, hKn, hKfi, r, B_A, hB0, hBr, hBmono, hBact⟩ :=
      @exists_finiteIndex_unipotent_action_on_fg_commGroup H₀ A _ _ commA hA_fg α
    let B : Fin (r + 1) → Subgroup H₀ := fun j ↦
      ((B_A j).comap (QuotientGroup.mk' D₁_in)).map D₀.subtype
    refine ⟨K, hKn, hKfi, r, B, ?_, ?_, ?_, ?_⟩
    · ext x
      simp only [B, hB0, Subgroup.mem_map, Subgroup.mem_comap, Subgroup.mem_bot,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.coe_subtype]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hx; exact ⟨⟨x, hD₁le hx⟩, hx, rfl⟩
    · ext x
      simp only [B, hBr, Subgroup.mem_map, Subgroup.mem_comap, Subgroup.mem_top,
        Subgroup.coe_subtype, true_and]
      constructor
      · rintro ⟨u, rfl⟩; exact u.property
      · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
    · intro j x hx
      obtain ⟨u, hu, rfl⟩ := hx
      exact ⟨u, hBmono j hu, rfl⟩
    · intro g hg j x hx
      obtain ⟨u, hu, rfl⟩ := hx
      have hu_inv : (QuotientGroup.mk u⁻¹ : A) ∈ B_A j.succ := (B_A j.succ).inv_mem hu
      have hcomm_A := hBact g hg j (QuotientGroup.mk u⁻¹) hu_inv
      have hmem_D₀ : ⁅u.val, g.val⁆ ∈ D₀ := by
        rw [commutatorElement_def]
        have h1 : g.val * u.val⁻¹ * g.val⁻¹ ∈ D₀ :=
            hD₀_n.conj_mem u.val⁻¹ (D₀.inv_mem u.property) g.val
        have : u.val * g.val * u.val⁻¹ * g.val⁻¹ = u.val * (g.val * u.val⁻¹ * g.val⁻¹) := by group
        rw [this]; exact D₀.mul_mem u.property h1
      refine ⟨⟨⁅u.val, g.val⁆, hmem_D₀⟩, ?_, rfl⟩
      have hEq : QuotientGroup.mk' D₁_in (⟨⁅u.val, g.val⁆, hmem_D₀⟩ : D₀) =
          (QuotientGroup.mk u⁻¹ : A)⁻¹ * α g.val (QuotientGroup.mk u⁻¹) := by
        change QuotientGroup.mk (⟨⁅u.val, g.val⁆, hmem_D₀⟩ : D₀) =
          (QuotientGroup.mk u⁻¹ : A)⁻¹ *
            QuotientGroup.mk (⟨g.val * u.val⁻¹ * g.val⁻¹,
              hD₀_n.conj_mem u.val⁻¹ (D₀.inv_mem u.property) g.val⟩ : D₀)
        rw [← QuotientGroup.mk_inv, inv_inv, ← QuotientGroup.mk_mul]
        congr 1; ext; simp only [Subgroup.coe_mul, commutatorElement_def]; group
      change QuotientGroup.mk' D₁_in (⟨⁅u.val, g.val⁆, hmem_D₀⟩ : D₀) ∈ B_A j.castSucc
      rw [hEq]
      exact hcomm_A
  choose K_i hK_n hK_fi r_i B_i hB_0 hB_last _ hB_act using hstep_factor
  let K_all : Subgroup H₀ := ⨅ i : Fin s, K_i i
  have hKall_fi : K_all.FiniteIndex := by
    have haux : ∀ (n : ℕ) (f : Fin n → Subgroup H₀),
        (∀ i, (f i).FiniteIndex) → (⨅ i : Fin n, f i).FiniteIndex := by
      intro n
      induction n with
      | zero =>
        intro f _
        have : (⨅ i : Fin 0, f i) = ⊤ := iInf_of_empty _
        rw [this]; infer_instance
      | succ n ih =>
        intro f hf
        have heq : (⨅ i : Fin (n + 1), f i) = f 0 ⊓ ⨅ i : Fin n, f i.succ := by
          refine le_antisymm (le_inf (iInf_le _ 0) (le_iInf fun i ↦ iInf_le _ i.succ)) ?_
          exact le_iInf fun i ↦ Fin.cases inf_le_left (fun j ↦ inf_le_right.trans (iInf_le _ j)) i
        rw [heq]
        have : (f 0).FiniteIndex := hf 0
        have : (⨅ i : Fin n, f i.succ).FiniteIndex := ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
        infer_instance
    exact haux s K_i hK_fi
  let K_G : Subgroup G := K_all.map H₀.subtype
  have hKG_le : K_G ≤ H₀ := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hKG_fi : K_G.FiniteIndex := by
    have hsub : K_G.subgroupOf H₀ = K_all := by
      ext ⟨g, hg⟩
      simp only [Subgroup.mem_subgroupOf, K_G, Subgroup.mem_map, Subgroup.coe_subtype]
      constructor
      · rintro ⟨x, hx, hxe⟩; have hxeq : x = ⟨g, hg⟩ := Subtype.ext hxe; exact hxeq ▸ hx
      · intro h; exact ⟨⟨g, hg⟩, h, rfl⟩
    have hidx : K_G.index ≠ 0 := by
      rw [← Subgroup.relIndex_mul_index hKG_le]
      have h1 : K_G.relIndex H₀ ≠ 0 := by
        change (K_G.subgroupOf H₀).index ≠ 0
        rw [hsub]
        exact Subgroup.index_ne_zero
      exact mul_ne_zero h1 Subgroup.index_ne_zero
    exact ⟨hidx⟩
  let H₁ : Subgroup G := K_G.normalCore
  have hH₁_n : H₁.Normal := inferInstance
  have hH₁_fi : H₁.FiniteIndex := Subgroup.finiteIndex_normalCore K_G
  have hH₁_le_H₀ : H₁ ≤ H₀ := (Subgroup.normalCore_le K_G).trans hKG_le
  have hH₁_poly : Group.IsPolycyclic H₁ := by
    have : Group.IsPolycyclic (H₁.subgroupOf H₀) := Group.IsPolycyclic.subgroup _
    exact (Group.isPolycyclic_congr (Subgroup.subgroupOfEquivOfLe hH₁_le_H₀)).mp inferInstance
  let ι_H₁ : H₁ →* H₀ :=
    { toFun := fun x ↦ ⟨x.val, hH₁_le_H₀ x.property⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hι_inj : Function.Injective ι_H₁ := fun a b h ↦
    Subtype.ext (congrArg (Subtype.val : H₀ → G) h)
  have hι_mem : ∀ (x : H₁) (i : Fin s), ι_H₁ x ∈ K_i i := by
    intro x i
    obtain ⟨y, hy, hye⟩ := Subgroup.normalCore_le K_G x.property
    have hxy : ι_H₁ x = y := Subtype.ext hye.symm
    exact hxy ▸ (Subgroup.mem_iInf.mp hy i)
  have hι_in_comm : ∀ (i : Fin s) (g : H₁), g ∈ commutator H₁ →
      (⟨ι_H₁ g, hι_mem g i⟩ : K_i i) ∈ commutator (K_i i) := by
    intro i g hg
    let ι_Ki : H₁ →* K_i i :=
      { toFun := fun x ↦ ⟨ι_H₁ x, hι_mem x i⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    have hle : commutator H₁ ≤ (commutator (K_i i)).comap ι_Ki := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      change ⁅ι_Ki a, ι_Ki b⁆ ∈ commutator (K_i i)
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    exact hle hg
  have hlcs_der : ∀ t : ℕ, t ≤ s →
      ∃ N : ℕ, Subgroup.lowerCentralSeries (commutator H₁) N ≤
        (Subgroup.derivedSeries H₀ t).comap ι_H₁ := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨0, ?_⟩
      rw [Subgroup.derivedSeries_zero]; exact le_top
    | succ t ih =>
      intro hts
      obtain ⟨N, hN⟩ := ih (Nat.le_of_succ_le hts)
      let i : Fin s := ⟨t, hts⟩
      have hstep_m : ∀ m : ℕ, m ≤ r_i i →
          Subgroup.lowerCentralSeries (commutator H₁) (N + m) ≤
            (B_i i ⟨r_i i - m, by omega⟩).comap ι_H₁ := by
        intro m
        induction m with
        | zero =>
          intro _
          have hlast : B_i i ⟨r_i i - 0, by omega⟩ = Subgroup.derivedSeries H₀ t := by
            convert hB_last i using 2; ext; simp
          rw [Nat.add_zero, hlast]
          exact hN
        | succ m ihm =>
          intro hm
          have hprev := ihm (by omega)
          rw [← Nat.add_assoc, Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
          intro x hx y hy
          change ι_H₁ ⁅x, y⁆ ∈ B_i i ⟨r_i i - (m + 1), by omega⟩
          rw [map_commutatorElement]
          let j : Fin (r_i i) := ⟨r_i i - (m + 1), by omega⟩
          have hx_in : ι_H₁ x ∈ B_i i j.succ := by
            have h1 : ι_H₁ x ∈ B_i i ⟨r_i i - m, by omega⟩ := hprev hx
            have hj : j.succ = ⟨r_i i - m, by omega⟩ := by ext; simp [j]; omega
            exact hj.symm ▸ h1
          exact hB_act i ⟨ι_H₁ y, hι_mem y i⟩ (hι_in_comm i y hy) j (ι_H₁ x) hx_in
      refine ⟨N + r_i i, ?_⟩
      have h0eq : B_i i ⟨r_i i - r_i i, by omega⟩ = Subgroup.derivedSeries H₀ (t + 1) := by
        convert hB_0 i using 2; ext; simp
      rw [← h0eq]
      exact hstep_m (r_i i) le_rfl
  have hcommH₁_nil : Group.IsNilpotent (commutator H₁) := by
    obtain ⟨N, hN⟩ := hlcs_der s le_rfl
    rw [Subgroup.isNilpotent_iff_lowerCentralSeries]
    refine ⟨N, eq_bot_iff.mpr fun x hx ↦ ?_⟩
    have hmem : ι_H₁ x ∈ Subgroup.derivedSeries H₀ s := hN hx
    rw [hs, Subgroup.mem_bot] at hmem
    rw [Subgroup.mem_bot]
    exact hι_inj (hmem.trans (map_one ι_H₁).symm)
  obtain ⟨F₁, hF₁_char, hF₁_nil, hF₁_dom, hF₁_cent⟩ :=
    exists_fittingSubgroup_of_isPolycyclic (H := H₁)
  have hcommH₁_le_F₁ : commutator H₁ ≤ F₁ := hF₁_dom (commutator H₁) inferInstance hcommH₁_nil
  have char_in_normal_is_normal : ∀ (S : Subgroup H₁), S.Characteristic →
      (S.map H₁.subtype).Normal := by
    intro S hSchar
    refine ⟨fun x hx g ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx
    let conjG : MulAut H₁ :=
      { toFun := fun z ↦ ⟨g * z.val * g⁻¹, hH₁_n.conj_mem z.val z.property g⟩
        invFun := fun z ↦ ⟨g⁻¹ * z.val * g, by simpa using hH₁_n.conj_mem z.val z.property g⁻¹⟩
        left_inv := fun z ↦ by ext; group
        right_inv := fun z ↦ by ext; group
        map_mul' := fun a b ↦ by ext; simp only [Subgroup.coe_mul]; group }
    have hmem : conjG y ∈ S :=
      (congrArg (fun T : Subgroup H₁ ↦ conjG y ∈ T)
        (Subgroup.Characteristic.fixed hSchar conjG⁻¹)).mp (by simpa using hy)
    exact ⟨conjG y, hmem, rfl⟩
  let F : Subgroup G := F₁.map H₁.subtype
  have hF_n : F.Normal := char_in_normal_is_normal F₁ hF₁_char
  have hF_le_H₁ : F ≤ H₁ := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hF_fg : Group.FG F := fg_subgroup_of_isVirtuallyPolycyclic F
  have hF_equiv : F₁ ≃* F := F₁.equivMapOfInjective H₁.subtype Subtype.val_injective
  have hF_nil : Group.IsNilpotent F := Group.nilpotent_of_mulEquiv hF_equiv
  have hF_tf : ∀ x : F, ∀ k : ℕ, 0 < k → x ^ k = 1 → x = 1 := by
    refine torsionFree_of_center_torsionFree fun z hz k hk hzk ↦ ?_
    let ZF := Subgroup.center F
    let commZF : CommGroup ZF :=
      { (inferInstance : Group ZF) with
        mul_comm := fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp a.property b).symm }
    have hZF_fg : Group.FG ZF := by
      have h1 : Group.FG (ZF.map F.subtype) := fg_subgroup_of_isVirtuallyPolycyclic _
      let eZ : ZF ≃* ZF.map F.subtype := ZF.equivMapOfInjective F.subtype Subtype.val_injective
      exact Group.fg_of_surjective (f := eZ.symm.toMonoidHom) eZ.symm.surjective
    have hTZ_fin : Finite (@CommGroup.torsion ZF commZF) :=
      @finite_torsion_of_fg_commGroup ZF commZF hZF_fg
    let TZ_G : Subgroup G := (@CommGroup.torsion ZF commZF).map (F.subtype.comp ZF.subtype)
    have hTZ_G_fin : Finite TZ_G := by
      let eT : @CommGroup.torsion ZF commZF ≃* TZ_G :=
        (@CommGroup.torsion ZF commZF).equivMapOfInjective (F.subtype.comp ZF.subtype)
          (Subtype.val_injective.comp Subtype.val_injective)
      exact Finite.of_equiv _ eT.toEquiv
    have hTZ_G_norm : TZ_G.Normal := by
      refine ⟨fun x hx g ↦ ?_⟩
      obtain ⟨t, ht, rfl⟩ := hx
      have hgF : g * t.val.val * g⁻¹ ∈ F := hF_n.conj_mem t.val.val t.val.property g
      have hgZ : (⟨g * t.val.val * g⁻¹, hgF⟩ : F) ∈ ZF := by
        rw [Subgroup.mem_center_iff]
        intro f; ext
        have hf' : g⁻¹ * f.val * g ∈ F := by simpa using hF_n.conj_mem f.val f.property g⁻¹
        have hc := congrArg Subtype.val
            (Subgroup.mem_center_iff.mp t.property ⟨g⁻¹ * f.val * g, hf'⟩)
        simp only [Subgroup.coe_mul] at hc
        change f.val * (g * t.val.val * g⁻¹) = (g * t.val.val * g⁻¹) * f.val
        calc f.val * (g * t.val.val * g⁻¹) = g * ((g⁻¹ * f.val * g) * t.val.val) * g⁻¹ := by group
          _ = g * (t.val.val * (g⁻¹ * f.val * g)) * g⁻¹ := by rw [hc]
          _ = (g * t.val.val * g⁻¹) * f.val := by group
      have hord : IsOfFinOrder (⟨⟨g * t.val.val * g⁻¹, hgF⟩, hgZ⟩ : ZF) := by
        have ht' : IsOfFinOrder t := ht
        rw [isOfFinOrder_iff_pow_eq_one] at ht' ⊢
        obtain ⟨m, hm, hmt⟩ := ht'
        refine ⟨m, hm, Subtype.ext (Subtype.ext ?_)⟩
        have htm : t.val.val ^ m = 1 := congrArg (fun a : ZF ↦ a.val.val) hmt
        change (g * t.val.val * g⁻¹) ^ m = 1
        rw [conj_pow, htm, mul_one, mul_inv_cancel]
      exact ⟨⟨⟨g * t.val.val * g⁻¹, hgF⟩, hgZ⟩, hord, rfl⟩
    have hTZ_bot : TZ_G = ⊥ := hnoFin TZ_G hTZ_G_norm hTZ_G_fin
    have hz_ord : IsOfFinOrder (⟨z, hz⟩ : ZF) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, Subtype.ext hzk⟩
    have hz_in : z.val ∈ TZ_G := ⟨⟨z, hz⟩, hz_ord, rfl⟩
    rw [hTZ_bot, Subgroup.mem_bot] at hz_in
    exact Subtype.ext hz_in
  have hF₁_n : F₁.Normal := inferInstance
  let Q := H₁ ⧸ F₁
  have hQ_comm : ∀ x y : Q, x * y = y * x := by
    intro x y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    rw [← commutatorElement_eq_one_iff_mul_comm]
    change QuotientGroup.mk ⁅a, b⁆ = (1 : Q)
    rw [QuotientGroup.eq_one_iff]
    exact hcommH₁_le_F₁
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  let commQ : CommGroup Q := { (inferInstance : Group Q) with mul_comm := hQ_comm }
  have hQ_fg : Group.FG Q := Group.fg_of_surjective (QuotientGroup.mk'_surjective F₁)
  have hTQ_fin : Finite (@CommGroup.torsion Q commQ) :=
    @finite_torsion_of_fg_commGroup Q commQ hQ_fg
  let e : ℕ := Nat.card (@CommGroup.torsion Q commQ)
  have he_pos : 0 < e := Nat.card_pos
  let powE : Q →* Q := @powMonoidHom Q commQ.toCommMonoid e
  let Q_tf : Subgroup Q := powE.range
  have hQ_tf_tf : ∀ y ∈ Q_tf, ∀ k : ℕ, 0 < k → y ^ k = 1 → y = 1 := by
    rintro _ ⟨q, rfl⟩ k hk hqk
    have hq_ord : IsOfFinOrder q := isOfFinOrder_iff_pow_eq_one.mpr
      ⟨e * k, Nat.mul_pos he_pos hk, by rw [pow_mul]; exact hqk⟩
    have hlag : (⟨q, hq_ord⟩ : @CommGroup.torsion Q commQ) ^ e = 1 := pow_card_eq_one'
    exact congrArg Subtype.val hlag
  have hQ_tf_n : Q_tf.Normal :=
    ⟨fun x hx g ↦ by rw [hQ_comm g x, mul_assoc, mul_inv_cancel, mul_one]; exact hx⟩
  have hQQ_fin : Finite (Q ⧸ Q_tf) := by
    have hfg : Group.FG (Q ⧸ Q_tf) := Group.fg_of_surjective (QuotientGroup.mk'_surjective Q_tf)
    have hcomm : ∀ x y : Q ⧸ Q_tf, x * y = y * x := fun x y ↦ by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      change QuotientGroup.mk (a * b) = QuotientGroup.mk (b * a)
      rw [hQ_comm]
    let cQ : CommGroup (Q ⧸ Q_tf) := { (inferInstance : Group (Q ⧸ Q_tf)) with mul_comm := hcomm }
    have hTfin : Finite (@CommGroup.torsion (Q ⧸ Q_tf) cQ) :=
      @finite_torsion_of_fg_commGroup (Q ⧸ Q_tf) cQ hfg
    refine Finite.of_surjective (Subtype.val : @CommGroup.torsion (Q ⧸ Q_tf) cQ → Q ⧸ Q_tf)
      fun x ↦ ?_
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective x
    have hord : IsOfFinOrder (QuotientGroup.mk q : Q ⧸ Q_tf) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨e, he_pos, by
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact ⟨q, rfl⟩⟩
    exact ⟨⟨QuotientGroup.mk q, hord⟩, rfl⟩
  let H_in : Subgroup H₁ := Q_tf.comap (QuotientGroup.mk' F₁)
  have hH_in_fi : H_in.FiniteIndex := by
    let ψ : H₁ ⧸ H_in → Q ⧸ Q_tf :=
      Quotient.lift (fun x : H₁ ↦ QuotientGroup.mk (QuotientGroup.mk' F₁ x)) fun a b hab ↦ by
        have hmem : QuotientGroup.mk' F₁ (a⁻¹ * b) ∈ Q_tf := QuotientGroup.leftRel_apply.mp hab
        refine QuotientGroup.eq.mpr ?_
        simpa [map_mul, map_inv] using hmem
    have hψ : Function.Injective ψ := fun q₁ q₂ h ↦ by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₂
      change (QuotientGroup.mk (QuotientGroup.mk' F₁ a) : Q ⧸ Q_tf) =
        QuotientGroup.mk (QuotientGroup.mk' F₁ b) at h
      have hmem : (QuotientGroup.mk' F₁ a)⁻¹ * QuotientGroup.mk' F₁ b ∈ Q_tf :=
        QuotientGroup.eq.mp h
      refine QuotientGroup.eq.mpr ?_
      change QuotientGroup.mk' F₁ (a⁻¹ * b) ∈ Q_tf
      simpa [map_mul, map_inv] using hmem
    have : Finite (H₁ ⧸ H_in) := Finite.of_injective ψ hψ
    exact Subgroup.finiteIndex_of_finite_quotient
  have hF₁_le_Hin : F₁ ≤ H_in := fun x hx ↦ by
    change QuotientGroup.mk' F₁ x ∈ Q_tf
    have h1 : (QuotientGroup.mk x : Q) = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [QuotientGroup.mk'_apply, h1]
    exact Q_tf.one_mem
  have hH_in_char : H_in.Characteristic := Subgroup.characteristic_iff_comap_eq.mpr fun φ ↦ by
    ext x
    simp only [H_in, Subgroup.mem_comap, QuotientGroup.mk'_apply, Q_tf, MonoidHom.mem_range, powE,
      powMonoidHom_apply]
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      refine ⟨QuotientGroup.mk (φ⁻¹ y), ?_⟩
      rw [← QuotientGroup.mk_pow] at hq ⊢
      have hdiff : (y ^ e)⁻¹ * φ x ∈ F₁ := QuotientGroup.eq.mp hq
      have hfix := Subgroup.Characteristic.fixed hF₁_char φ
      have hdiff' : φ⁻¹ ((y ^ e)⁻¹ * φ x) ∈ F₁ :=
        (congrArg (fun T : Subgroup H₁ ↦ φ⁻¹ ((y ^ e)⁻¹ * φ x) ∈ T) hfix).mp (by simpa using hdiff)
      have hφx : φ⁻¹ (φ x) = x := MulEquiv.symm_apply_apply φ x
      rw [map_mul, map_inv, map_pow, hφx] at hdiff'
      exact QuotientGroup.eq.mpr hdiff'
    · rintro ⟨q, hq⟩
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      refine ⟨QuotientGroup.mk (φ y), ?_⟩
      rw [← QuotientGroup.mk_pow] at hq ⊢
      have hdiff : (y ^ e)⁻¹ * x ∈ F₁ := QuotientGroup.eq.mp hq
      have hfix := Subgroup.Characteristic.fixed hF₁_char φ⁻¹
      have hdiff' : φ ((y ^ e)⁻¹ * x) ∈ F₁ :=
        (congrArg (fun T : Subgroup H₁ ↦ φ ((y ^ e)⁻¹ * x) ∈ T) hfix).mp (by simpa using hdiff)
      rw [map_mul, map_inv, map_pow] at hdiff'
      exact QuotientGroup.eq.mpr hdiff'
  let H : Subgroup G := H_in.map H₁.subtype
  have hH_n : H.Normal := char_in_normal_is_normal H_in hH_in_char
  have hH_le_H₁ : H ≤ H₁ := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hH_fi : H.FiniteIndex := by
    have hsub : H.subgroupOf H₁ = H_in := by
      ext ⟨g, hg⟩
      simp only [Subgroup.mem_subgroupOf, H, Subgroup.mem_map, Subgroup.coe_subtype]
      constructor
      · rintro ⟨x, hx, hxe⟩; have hxeq : x = ⟨g, hg⟩ := Subtype.ext hxe; exact hxeq ▸ hx
      · intro h; exact ⟨⟨g, hg⟩, h, rfl⟩
    have hidx : H.index ≠ 0 := by
      rw [← Subgroup.relIndex_mul_index hH_le_H₁]
      have h1 : H.relIndex H₁ ≠ 0 := by
        change (H.subgroupOf H₁).index ≠ 0; rw [hsub]; exact Subgroup.index_ne_zero
      exact mul_ne_zero h1 Subgroup.index_ne_zero
    exact ⟨hidx⟩
  have hH_poly : Group.IsPolycyclic H := by
    have : Group.IsPolycyclic (H.subgroupOf H₁) := Group.IsPolycyclic.subgroup _
    exact (Group.isPolycyclic_congr (Subgroup.subgroupOfEquivOfLe hH_le_H₁)).mp inferInstance
  have hF_le_H : F ≤ H := by rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hF₁_le_Hin hx, rfl⟩
  have hC_H_F : ∀ x ∈ H, (∀ y ∈ F, x * y = y * x) → x ∈ F := by
    rintro _ ⟨x, _, rfl⟩ hcomm
    exact ⟨x, hF₁_cent x fun y hy ↦ Subtype.ext (hcomm y.val ⟨y, hy, rfl⟩), rfl⟩
  have hcommH_le_F : commutator H ≤ F.subgroupOf H := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    have h1 : ⁅(⟨a.val, hH_le_H₁ a.property⟩ : H₁), ⟨b.val, hH_le_H₁ b.property⟩⁆ ∈ F₁ :=
      hcommH₁_le_F₁ (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
    have hmemH : ⁅a.val, b.val⁆ ∈ H :=
      H.mul_mem (H.mul_mem (H.mul_mem a.property b.property) (H.inv_mem a.property))
          (H.inv_mem b.property)
    exact ⟨⟨⁅a.val, b.val⁆, hH_le_H₁ hmemH⟩, h1, rfl⟩
  have hHF_tf : ∀ q : H ⧸ F.subgroupOf H, ∀ k : ℕ, 0 < k → q ^ k = 1 → q = 1 := by
    intro q k hk hqk
    obtain ⟨⟨x, hxH⟩, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y, hyHin, rfl⟩ := hxH
    have hpow : (QuotientGroup.mk y : Q) ^ k = 1 := by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hqk ⊢
      obtain ⟨z, hzF₁, hzeq⟩ := hqk
      have hyz : y ^ k = z := Subtype.ext (by simpa using hzeq.symm)
      exact hyz ▸ hzF₁
    have hy1 : (QuotientGroup.mk y : Q) = 1 := hQ_tf_tf _ hyHin k hk hpow
    rw [QuotientGroup.eq_one_iff] at hy1 ⊢
    exact ⟨y, hy1, rfl⟩
  have hF_max : ∀ K : Subgroup G, K.Normal → K ≤ H → Group.IsNilpotent K → K ≤ F := by
    intro K _ hKH hKnil
    have hKH₁ : K ≤ H₁ := hKH.trans hH_le_H₁
    have hKsub_nil : Group.IsNilpotent (K.subgroupOf H₁) :=
      Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hKH₁).symm
    exact fun x hx ↦ ⟨⟨x, hKH₁ hx⟩, hF₁_dom (K.subgroupOf H₁) inferInstance hKsub_nil hx, rfl⟩
  exact ⟨H, F, hH_n, hF_n, hH_fi, hH_poly, hF_le_H, hF_fg, hF_nil, hF_tf, hC_H_F,
    hcommH_le_F, hHF_tf, hF_max⟩

end MalcevStructure

end PaperLib
