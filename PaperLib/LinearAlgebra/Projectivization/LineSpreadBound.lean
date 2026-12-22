module

public import PaperLib.LinearAlgebra.Projectivization.PseudoArc

import PaperLib.LinearAlgebra.Projectivization.SpreadAlgebra
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Line Pseudo-Arc Spread Obstruction Bound

This module establishes the main cardinality obstruction underlying the Ball–Gamboa–Lavrauw
Desarguesian spread extension theorem for pseudo-arcs of lines (`h = 2`) over finite fields,
proved strictly under standard Lean axioms on top of
`PaperLib.LinearAlgebra.Projectivization.SpreadAlgebra` and
`PaperLib.LinearAlgebra.Projectivization.PseudoArc`.

## Main results

* `Projectivization.card_le_of_not_subsetDesarguesianSpread_line_pseudoArc`

## References

* S. Ball, G. Gamboa, and M. Lavrauw, *On additive MDS codes over small fields*,
  Adv. Math. Commun. **17**(4) (2023), 828–844.
* Sam Adriaensen, Simeon Ball, *On additive MDS codes with linear projections*, arXiv:2209.09767
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Projectivization

section LinePseudoArcObstruction

private theorem bgl_finrank_iSup_le_sum {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (s : Finset ι) (f : ι → Submodule F V) :
    Module.finrank F (⨆ i ∈ s, f i : Submodule F V) ≤ ∑ i ∈ s, Module.finrank F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (f a) (⨆ i ∈ s, f i)
    omega

private theorem bgl_disjoint_iSup_of_pseudoArc {F V ι : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] [DecidableEq ι] {k : ℕ} {π : ι → Submodule F V}
    (hπ : IsPseudoArc 2 k π) {s : Finset ι} (hs : s.card = k) {i : ι} (hi : i ∈ s) :
    Disjoint (π i) (⨆ j ∈ s.erase i, π j) := by
  obtain ⟨hV, hdim, _, hspan⟩ := isPseudoArc_iff.mp hπ
  have hsup : (⨆ j ∈ s, π j) = π i ⊔ (⨆ j ∈ s.erase i, π j) := by
    rw [← Finset.iSup_insert, Finset.insert_erase hi]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (π i) (⨆ j ∈ s.erase i, π j)
  rw [← hsup, hspan s hs, finrank_top, hV, hdim i] at h1
  have hle : Module.finrank F (⨆ j ∈ s.erase i, π j : Submodule F V) ≤ (k - 1) * 2 :=
    (bgl_finrank_iSup_le_sum (s.erase i) π).trans
      (by simp [hdim, Finset.card_erase_of_mem hi, hs])
  have hinf0 : Module.finrank F ↥(π i ⊓ (⨆ j ∈ s.erase i, π j)) = 0 := by
    have hk1 : 1 ≤ k := by have := Finset.card_pos.mpr ⟨i, hi⟩; omega
    have : 2 + (k - 1) * 2 = k * 2 := by
      conv_rhs => rw [show k = 1 + (k - 1) by omega, Nat.add_mul, one_mul]
    omega
  exact disjoint_iff.mpr (Submodule.finrank_eq_zero.mp hinf0)

private theorem bgl_sum_eq_zero_of_pseudoArc {F V ι : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {k : ℕ} {π : ι → Submodule F V}
    (hπ : IsPseudoArc 2 k π) {s : Finset ι} (hs : s.card = k) {v : ι → V}
    (hv : ∀ i ∈ s, v i ∈ π i) (hsum : ∑ i ∈ s, v i = 0) :
    ∀ i ∈ s, v i = 0 := by
  classical
  intro i hi
  have hneg : v i = -(∑ j ∈ s.erase i, v j) := by
    have := Finset.add_sum_erase s v hi; rw [hsum] at this
    exact eq_neg_of_add_eq_zero_left this
  have hmem : v i ∈ ⨆ j ∈ s.erase i, π j := by
    rw [hneg]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj ↦ ?_)
    exact Submodule.mem_iSup_of_mem j
      (Submodule.mem_iSup_of_mem hj (hv j (Finset.mem_of_mem_erase hj)))
  exact Submodule.disjoint_def.mp (bgl_disjoint_iSup_of_pseudoArc hπ hs hi) (v i) (hv i hi) hmem

private theorem bgl_isDesarguesianSpread_map {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {E : Type*} [Field E] [Algebra F E] {k : ℕ} {S : Set (Submodule F V)}
    (hS : IsDesarguesianSpread E k S) (e : V ≃ₗ[F] W) :
    IsDesarguesianSpread E k ((Submodule.map e.toLinearMap) '' S) := by
  obtain ⟨e₀, rfl⟩ := (isDesarguesianSpread_iff E).mp hS
  rw [isDesarguesianSpread_iff E]
  refine ⟨e₀.trans e, ?_⟩
  ext U; simp only [Set.mem_image]
  exact ⟨fun ⟨_, ⟨T, hT, rfl⟩, h⟩ ↦ ⟨T, hT, by rw [← h, ← Submodule.map_comp]; rfl⟩,
    fun ⟨T, hT, h⟩ ↦ ⟨T.map e₀.toLinearMap, ⟨T, hT, rfl⟩, by rw [← h, ← Submodule.map_comp]; rfl⟩⟩

private theorem bgl_exists_algHom_of_proj {F E V W ι R : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (hh : Module.finrank F E = 2) (hW : Module.finrank F W = 2)
    {π : ι → Submodule F V} {A : Set ι}
    (hsub : ∃ S : Set (Submodule F (V ⧸ (⨆ i ∈ A, π i))),
      IsDesarguesianSpread E 2 S ∧ Set.range (projSystemProjSet π A) ⊆ S)
    (q : V →ₗ[F] W × W) (hq_surj : Function.Surjective q)
    (hq_ker : LinearMap.ker q = ⨆ i ∈ A, π i)
    {i₀ i₁ i₂ : ι} (hi₀ : i₀ ∉ A) (hi₁ : i₁ ∉ A) (hi₂ : i₂ ∉ A)
    (h0 : (π i₀).map q = LinearMap.range (LinearMap.inl F W W))
    (h1 : (π i₁).map q = LinearMap.range (LinearMap.inr F W W))
    (h2 : (π i₂).map q = LinearMap.range (LinearMap.prod LinearMap.id LinearMap.id : W →ₗ[F] W × W))
    (idx : R → ι) (hidx : ∀ r : R, idx r ∉ A) (U : R → Module.End F W)
    (hU : ∀ r : R, (π (idx r)).map q =
      LinearMap.range (LinearMap.prod (U r) LinearMap.id : W →ₗ[F] W × W)) :
    ∃ ψ : E →ₐ[F] Module.End F W, ∀ r : R, U r ∈ Set.range ψ := by
  obtain ⟨S, hSp, hrange⟩ := hsub
  let e1 : (V ⧸ (⨆ i ∈ A, π i)) ≃ₗ[F] (V ⧸ LinearMap.ker q) :=
    Submodule.quotEquivOfEq _ _ hq_ker.symm
  let eQ : (V ⧸ (⨆ i ∈ A, π i)) ≃ₗ[F] (W × W) :=
    e1.trans (LinearMap.quotKerEquivOfSurjective q hq_surj)
  have hmap_eq : ∀ j : ι, ((π j).map (⨆ i ∈ A, π i).mkQ).map eQ.toLinearMap = (π j).map q :=
    fun j ↦ by rw [← Submodule.map_comp]; congr 1
  refine exists_algHom_of_subsetDesarguesianSpread_prod hh hW U
    ⟨(Submodule.map eQ.toLinearMap) '' S, bgl_isDesarguesianSpread_map hSp eQ, ?_, ?_, ?_, ?_⟩
  · rw [← h0, ← hmap_eq i₀]; exact Set.mem_image_of_mem _ (hrange ⟨⟨i₀, hi₀⟩, rfl⟩)
  · rw [← h1, ← hmap_eq i₁]; exact Set.mem_image_of_mem _ (hrange ⟨⟨i₁, hi₁⟩, rfl⟩)
  · rw [← h2, ← hmap_eq i₂]; exact Set.mem_image_of_mem _ (hrange ⟨⟨i₂, hi₂⟩, rfl⟩)
  · intro r; rw [← hU r, ← hmap_eq (idx r)]
    exact Set.mem_image_of_mem _ (hrange ⟨⟨idx r, hidx r⟩, rfl⟩)

private def bglIsScalar {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    (L : Module.End F W) : Prop :=
  ∃ c : F, L = c • (1 : Module.End F W)

private theorem bgl_exists_ne_zero {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    (hW : Module.finrank F W = 2) : ∃ w₀ : W, w₀ ≠ 0 := by
  by_contra h; push Not at h
  have : Subsingleton W := ⟨fun x y ↦ by rw [h x, h y]⟩
  have := Module.finrank_zero_of_subsingleton (R := F) (M := W); omega

private theorem bgl_one_ne_zero {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    (hW : Module.finrank F W = 2) : (1 : Module.End F W) ≠ 0 := fun h0 ↦ by
  obtain ⟨w, hw⟩ := bgl_exists_ne_zero hW
  exact hw (LinearMap.congr_fun h0 w)

private theorem bgl_scalar_arc_bound {F I : Type*} [Field F] [Finite F] [Fintype I]
    {k : ℕ} (hk : 3 ≤ k) (vvec : I → (Fin k → F))
    (hli : ∀ t : Finset I, t.card = k → ∀ c : I → F,
      (∑ i ∈ t, c i • vvec i = 0) → ∀ i ∈ t, c i = 0)
    (d : Fin (k - 3) → I) (hd_inj : Function.Injective d)
    (hd_val : ∀ m : Fin (k - 3), vvec (d m) = Pi.single ⟨m.val + 3, by omega⟩ 1) :
    Fintype.card I ≤ Nat.card F + k - 1 ∧
      (Odd (Nat.card F) → Fintype.card I ≤ Nat.card F + k - 2) := by
  classical
  let D : Finset I := Finset.univ.image d
  have hD_card : D.card = k - 3 := by
    rw [Finset.card_image_of_injective _ hd_inj, Finset.card_univ, Fintype.card_fin]
  let J := {i : I // i ∉ D}
  have hcard_J : Fintype.card J = Fintype.card I - (k - 3) := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hD_card]
  let proj3 : (Fin k → F) →ₗ[F] (Fin 3 → F) :=
    { toFun := fun x m ↦ x ⟨m.val, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hproj3_ker : ∀ x : Fin k → F, proj3 x = 0 →
      x = ∑ m : Fin (k - 3), x ⟨m.val + 3, by omega⟩ • Pi.single ⟨m.val + 3, by omega⟩ 1 :=
    fun x hx ↦ by
      ext j; rw [Finset.sum_apply]
      by_cases hj3 : j.val < 3
      · have hxj : x j = 0 := congr_fun hx ⟨j.val, hj3⟩
        rw [hxj, Finset.sum_eq_zero]
        intro m _
        have hne : j ≠ ⟨m.val + 3, by omega⟩ := fun h ↦ by
          have := congr_arg Fin.val h; dsimp only at this; omega
        simp [Pi.single_eq_of_ne hne]
      · let m0 : Fin (k - 3) := ⟨j.val - 3, by omega⟩
        rw [Finset.sum_eq_single m0]
        · have hm0 : (⟨m0.val + 3, by omega⟩ : Fin k) = j := Fin.ext (by simp [m0]; omega)
          simp [hm0]
        · intro m _ hne
          have hjne : j ≠ ⟨m.val + 3, by omega⟩ := fun h ↦ hne (Fin.ext (by
            have := congr_arg Fin.val h; dsimp only [m0] at this ⊢; omega))
          simp [Pi.single_eq_of_ne hjne]
        · intro h; exact (h (Finset.mem_univ m0)).elim
  have hu_triple_li : ∀ (j₁ j₂ j₃ : J), j₁ ≠ j₂ → j₁ ≠ j₃ → j₂ ≠ j₃ →
      LinearIndependent F ![proj3 (vvec j₁.val), proj3 (vvec j₂.val), proj3 (vvec j₃.val)] :=
    fun j₁ j₂ j₃ h12 h13 h23 ↦ by
      rw [Fintype.linearIndependent_iff]; intro a ha
      set z := a 0 • vvec j₁.val + a 1 • vvec j₂.val + a 2 • vvec j₃.val
      have hz_eq := hproj3_ker z
        (by simpa [z, map_add, map_smul, Fin.sum_univ_three, add_assoc] using ha)
      let t : Finset I := insert j₁.val (insert j₂.val (insert j₃.val D))
      have h12' : j₂.val ≠ j₁.val := (Subtype.coe_ne_coe.mpr h12).symm
      have h13' : j₃.val ≠ j₁.val := (Subtype.coe_ne_coe.mpr h13).symm
      have h23' : j₃.val ≠ j₂.val := (Subtype.coe_ne_coe.mpr h23).symm
      have h1_not : j₁.val ∉ insert j₂.val (insert j₃.val D) := by
        simp [h12'.symm, h13'.symm, j₁.property]
      have h2_not : j₂.val ∉ insert j₃.val D := by simp [h23'.symm, j₂.property]
      have ht_card : t.card = k := by
        rw [Finset.card_insert_of_notMem h1_not, Finset.card_insert_of_notMem h2_not,
          Finset.card_insert_of_notMem j₃.property, hD_card]; omega
      let c : I → F := fun i ↦
        if i = j₁.val then a 0
        else if i = j₂.val then a 1
        else if i = j₃.val then a 2
        else if h : ∃ m : Fin (k - 3), d m = i then -(z ⟨h.choose.val + 3, by omega⟩)
        else 0
      have hc_sum : ∑ i ∈ t, c i • vvec i = 0 := by
        rw [Finset.sum_insert h1_not, Finset.sum_insert h2_not, Finset.sum_insert j₃.property]
        have hD_sum : ∑ i ∈ D, c i • vvec i = -z := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ hd_inj h)]
          have hcong : ∑ m : Fin (k - 3), c (d m) • vvec (d m) =
              -(∑ m : Fin (k - 3), z ⟨m.val + 3, by omega⟩ • Pi.single ⟨m.val +
                  3, by omega⟩ 1) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            have him : d m ∈ D := Finset.mem_image_of_mem _ (Finset.mem_univ m)
            have hex : ∃ m', d m' = d m := ⟨m, rfl⟩
            have hne1 : d m ≠ j₁.val := fun h ↦ j₁.property (h ▸ him)
            have hne2 : d m ≠ j₂.val := fun h ↦ j₂.property (h ▸ him)
            have hne3 : d m ≠ j₃.val := fun h ↦ j₃.property (h ▸ him)
            simp only [c, ite_eq_right hne1, ite_eq_right hne2, ite_eq_right hne3,
              dite_eq_left hex, hd_inj hex.choose_spec, hd_val, neg_smul]
          rw [hcong, ← hz_eq]
        have hc1 : c j₁.val = a 0 := ite_eq_left rfl
        have hc2 : c j₂.val = a 1 := by simp [c, h12']
        have hc3 : c j₃.val = a 2 := by simp [c, h13', h23']
        rw [hc1, hc2, hc3, hD_sum]; simp only [z]; abel
      have hall := hli t ht_card c hc_sum
      have ha0 : a 0 = 0 := by simpa [c] using hall j₁.val (Finset.mem_insert_self _ _)
      have ha1 : a 1 = 0 := by
        simpa [c, h12'] using
          hall j₂.val (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have ha2 : a 2 = 0 := by
        simpa [c, h13', h23'] using
          hall j₃.val
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      intro m; fin_cases m <;> assumption
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  by_cases hJ3 : 3 ≤ Fintype.card J
  · have hu_ne0 : ∀ j : J, proj3 (vvec j.val) ≠ 0 := fun j ↦ by
      obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_superset_card_eq
        (s := ({j} : Finset J)) (by simp : ({j} : Finset J).card ≤ 3) hJ3
      have hcard2 : (t.erase j).card = 2 := by
        rw [Finset.card_erase_of_mem (ht_sub (Finset.mem_singleton_self j)), ht_card]
      obtain ⟨j₂, j₃, h23, hpair⟩ := Finset.card_eq_two.mp hcard2
      have h12 : j ≠ j₂ := fun h ↦
        (Finset.mem_erase.mp (hpair ▸ Finset.mem_insert_self j₂ {j₃})).1 h.symm
      have h13 : j ≠ j₃ := fun h ↦
        (Finset.mem_erase.mp (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₃))).1
          h.symm
      exact (hu_triple_li j j₂ j₃ h12 h13 h23).ne_zero 0
    let p : J → Projectivization F (Fin 3 → F) := fun j ↦
      Projectivization.mk F (proj3 (vvec j.val)) (hu_ne0 j)
    have hp_inj : Function.Injective p := fun j₁ j₂ h12 ↦ by
      by_contra hne
      obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_superset_card_eq
        (s := ({j₁, j₂} : Finset J)) (by rw [Finset.card_pair hne]; omega) hJ3
      have hcard1 : ((t.erase j₁).erase j₂).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, ht_sub (by simp)⟩),
          Finset.card_erase_of_mem (ht_sub (by simp)), ht_card]
      obtain ⟨j₃, hj₃⟩ := Finset.card_eq_one.mp hcard1
      have hj₃_mem : j₃ ∈ (t.erase j₁).erase j₂ := hj₃ ▸ Finset.mem_singleton_self j₃
      have h23 : j₂ ≠ j₃ := (Finset.mem_erase.mp hj₃_mem).1.symm
      have h13 : j₁ ≠ j₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₃_mem).2).1.symm
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ (hu_ne0 j₁) (hu_ne0 j₂)).mp h12
      have hlin := Fintype.linearIndependent_iff.mp (hu_triple_li j₁ j₂ j₃ hne h13 h23) ![-1, a, 0]
        (by simp [Fin.sum_univ_three, ha])
      exact neg_ne_zero.mpr one_ne_zero (hlin 0)
    have hp_arc : ∀ ⦃p₁⦄, p₁ ∈ Set.range p → ∀ ⦃p₂⦄, p₂ ∈ Set.range p → ∀ ⦃p₃⦄, p₃ ∈ Set.range p →
        p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → p₃ ∉ joinLine p₁ p₂ := by
      rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩ _ ⟨j₃, rfl⟩ h12 h13 h23 hmem
      rw [← Subspace.mem_submodule_iff _ (hu_ne0 j₃), submodule_joinLine, submodule_mk,
        submodule_mk] at hmem
      obtain ⟨u₁, hu₁, u₂, hu₂, hsum⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
      have hlin := Fintype.linearIndependent_iff.mp
        (hu_triple_li j₁ j₂ j₃ (fun h ↦ h12 (congr_arg p h)) (fun h ↦ h13 (congr_arg p h))
          (fun h ↦ h23 (congr_arg p h)))
        ![a, b, -1] (by simp [Fin.sum_univ_three, hsum])
      exact neg_ne_zero.mpr one_ne_zero (hlin 2)
    have hncard_range : (Set.range p).ncard = Fintype.card J := by
      rw [Set.ncard_range_of_injective hp_inj, Nat.card_eq_fintype_card]
    have hle2 := (isPlanarArc_iff.mpr hp_arc).ncard_le_card_add_two (by simp)
    rw [hncard_range, hcard_J] at hle2
    refine ⟨by omega, fun hodd ↦ ?_⟩
    have hle1 := (isPlanarArc_iff.mpr hp_arc).ncard_le_card_add_one_of_odd (by simp) hodd
    rw [hncard_range, hcard_J] at hle1
    omega
  · exact ⟨by omega, fun _ ↦ by omega⟩

private theorem bgl_proj_ratio {F E V ι : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] {k : ℕ} (hh : Module.finrank F E = 2) (hk : 3 ≤ k)
    {π : ι → Submodule F V} {S₀ : Finset ι}
    (hproj : ∀ A : Finset ι, A ⊆ S₀ → A.card = k - 2 →
      ∃ S' : Set (Submodule F (V ⧸ (⨆ i ∈ (A : Set ι), π i))),
        IsDesarguesianSpread E 2 S' ∧ Set.range (projSystemProjSet π (A : Set ι)) ⊆ S')
    {s : Fin (k + 1) → ι} (hs_inj : Function.Injective s)
    (hs_mem : ∀ j : Fin (k + 1), s j ∈ S₀)
    (hW : Module.finrank F (π (s (Fin.last k))) = 2)
    (Φ : (Fin k → π (s (Fin.last k))) ≃ₗ[F] V)
    (hΦ_diag : ∀ w : π (s (Fin.last k)), Φ (fun _ ↦ w) = (w : V))
    (hΦ_single_mem : ∀ (j : Fin k) (w : π (s (Fin.last k))),
      Φ (Pi.single j w) ∈ π (s j.castSucc))
    (hΦ_coord : ∀ (j : Fin k) (v : V), v ∈ π (s j.castSucc) ↔ ∀ l ≠ j, Φ.symm v l = 0)
    (k0 : Fin k)
    (hΦ_mem_diag : ∀ v : V, v ∈ π (s (Fin.last k)) ↔ ∀ j : Fin k, Φ.symm v j = Φ.symm v k0)
    (T : {r : ι // r ∉ S₀} → Fin k → Module.End F (π (s (Fin.last k))))
    (TEquiv : {r : ι // r ∉ S₀} → Fin k → (π (s (Fin.last k)) ≃ₗ[F] π (s (Fin.last k))))
    (hTEquiv : ∀ r j w, TEquiv r j w = T r j w)
    (hT_mem : ∀ (r : {r : ι // r ∉ S₀}) (w : π (s (Fin.last k))),
      Φ (fun j ↦ T r j w) ∈ π r.val)
    (hT_repr : ∀ (r : {r : ι // r ∉ S₀}) (v : V),
      v ∈ π r.val → ∃ w : π (s (Fin.last k)), Φ.symm v = fun j ↦ T r j w)
    (a b : Fin k) (hab : a ≠ b) :
    ∃ ψ : E →ₐ[F] Module.End F (π (s (Fin.last k))),
      ∀ r : {r : ι // r ∉ S₀}, T r a * (TEquiv r b).symm.toLinearMap ∈ Set.range ψ := by
  classical
  let W := π (s (Fin.last k))
  let R := {r : ι // r ∉ S₀}
  let A : Finset ι := ((Finset.univ.erase b).erase a).image (fun l : Fin k ↦ s l.castSucc)
  have hAS₀ : A ⊆ S₀ := fun i hi ↦ by
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hi; exact hs_mem _
  have hAc : A.card = k - 2 := by
    rw [Finset.card_image_of_injective _ (fun x y h ↦ Fin.castSucc_injective k (hs_inj h)),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩),
      Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
    omega
  let q : V →ₗ[F] W × W :=
    LinearMap.prod ((LinearMap.proj a).comp Φ.symm.toLinearMap)
      ((LinearMap.proj b).comp Φ.symm.toLinearMap)
  have hq_surj : Function.Surjective q := fun ⟨u, w⟩ ↦
    ⟨Φ (Pi.single a u + Pi.single b w), by
      simp [q, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hab.symm]⟩
  have hq_ker : LinearMap.ker q = ⨆ i ∈ (A : Set ι), π i := by
    ext v
    simp only [LinearMap.mem_ker, Prod.ext_iff, LinearMap.prod_apply, Function.prod_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, Prod.fst_zero, Prod.snd_zero, q]
    constructor
    · rintro ⟨hva, hvb⟩
      change Φ.symm v a = 0 at hva
      change Φ.symm v b = 0 at hvb
      have hdecomp : v = ∑ l ∈ (Finset.univ.erase b).erase a, Φ (Pi.single l (Φ.symm v l)) := by
        have h1 : Φ.symm v = ∑ l : Fin k, Pi.single l (Φ.symm v l) := by
          ext m; simp [Finset.sum_apply, Pi.single_apply]
        have h2 := congr_arg Φ h1
        rw [Φ.apply_symm_apply, map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩),
          hvb, hva, Pi.single_zero, Pi.single_zero, map_zero, zero_add, zero_add] at h2
        exact h2
      rw [hdecomp]
      refine Submodule.sum_mem _ fun l hl ↦ Submodule.mem_iSup_of_mem (s l.castSucc) ?_
      exact Submodule.mem_iSup_of_mem (Finset.mem_image_of_mem _ hl) (hΦ_single_mem l _)
    · intro hv
      have hle : (⨆ i ∈ (A : Set ι), π i) ≤ LinearMap.ker q := by
        refine iSup₂_le fun i hi ↦ ?_
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hi
        have hla := (Finset.mem_erase.mp hl).1
        have hlb := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        intro x hx; have hx' := (hΦ_coord l x).mp hx
        exact Prod.ext (hx' a hla.symm) (hx' b hlb.symm)
      have := hle hv; exact ⟨congr_arg Prod.fst this, congr_arg Prod.snd this⟩
  refine bgl_exists_algHom_of_proj hh hW (hproj A hAS₀ hAc) q hq_surj hq_ker
    (i₀ := s a.castSucc) (i₁ := s b.castSucc) (i₂ := s (Fin.last k))
    (by simp [A, Fin.castSucc_injective k |>.eq_iff, hs_inj.eq_iff])
    (by simp [A, Fin.castSucc_injective k |>.eq_iff, hs_inj.eq_iff])
    (by simp [A, hs_inj.eq_iff, Fin.castSucc_ne_last])
    ?_ ?_ ?_ (fun r : R ↦ r.val) (fun r h ↦ r.property (hAS₀ h))
    (fun r ↦ T r a * (TEquiv r b).symm.toLinearMap) ?_
  · ext ⟨u, w⟩; simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.inl_apply]
    exact ⟨fun ⟨v, hv, hqv⟩ ↦ ⟨Φ.symm v a, by
        have h1 : Φ.symm v a = u := congr_arg Prod.fst hqv
        have h2 : Φ.symm v b = w := congr_arg Prod.snd hqv
        exact Prod.ext h1 ((hΦ_coord a v).mp hv b hab.symm ▸ h2)⟩,
      fun ⟨x, hx⟩ ↦ ⟨Φ (Pi.single a x), hΦ_single_mem a _,
        by simpa [q, Pi.single_eq_of_ne hab.symm] using hx⟩⟩
  · ext ⟨u, w⟩; simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.inr_apply]
    exact ⟨fun ⟨v, hv, hqv⟩ ↦ ⟨Φ.symm v b, by
        have h1 : Φ.symm v a = u := congr_arg Prod.fst hqv
        have h2 : Φ.symm v b = w := congr_arg Prod.snd hqv
        exact Prod.ext ((hΦ_coord b v).mp hv a hab ▸ h1) h2⟩,
      fun ⟨x, hx⟩ ↦ ⟨Φ (Pi.single b x), hΦ_single_mem b _,
        by simpa [q, Pi.single_eq_of_ne hab] using hx⟩⟩
  · ext ⟨u, w⟩; simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.prod_apply,
      Function.prod_apply, LinearMap.id_apply]
    exact ⟨fun ⟨v, hv, hqv⟩ ↦ ⟨Φ.symm v b, by
        have h1 : Φ.symm v a = u := congr_arg Prod.fst hqv
        have h2 : Φ.symm v b = w := congr_arg Prod.snd hqv
        exact Prod.ext
          (((hΦ_mem_diag v).mp hv a).trans ((hΦ_mem_diag v).mp hv b).symm ▸ h1) h2⟩,
      fun ⟨x, hx⟩ ↦ ⟨(x : V), x.property, by simpa [q, ← hΦ_diag x] using hx⟩⟩
  · intro r; ext ⟨u, w⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.prod_apply, Function.prod_apply,
      LinearMap.id_apply]
    constructor
    · rintro ⟨v, hv, hqv⟩; obtain ⟨x, hx⟩ := hT_repr r v hv
      refine ⟨T r b x, ?_⟩
      have h1 : Φ.symm v a = u := congr_arg Prod.fst hqv
      have h2 : Φ.symm v b = w := congr_arg Prod.snd hqv
      have h3 : (T r a * (TEquiv r b).symm.toLinearMap) (T r b x) = T r a x := by
        rw [mul_apply_eq_comp, LinearEquiv.coe_toLinearMap,
          ← hTEquiv r b x, (TEquiv r b).symm_apply_apply]
      exact Prod.ext (h3.trans (congr_fun hx a ▸ h1)) (congr_fun hx b ▸ h2)
    · rintro ⟨y, hy⟩
      refine ⟨Φ (fun l ↦ T r l ((TEquiv r b).symm y)), hT_mem r _, ?_⟩
      have h2 : T r b ((TEquiv r b).symm y) = y := by
        rw [← hTEquiv r b, (TEquiv r b).apply_symm_apply]
      simpa [q, mul_apply_eq_comp, h2] using hy

private theorem bgl_proj_shift {F E V ι : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] {k : ℕ} (hh : Module.finrank F E = 2) (hk : 3 ≤ k)
    {π : ι → Submodule F V} {S₀ : Finset ι}
    (hproj : ∀ A : Finset ι, A ⊆ S₀ → A.card = k - 2 →
      ∃ S' : Set (Submodule F (V ⧸ (⨆ i ∈ (A : Set ι), π i))),
        IsDesarguesianSpread E 2 S' ∧ Set.range (projSystemProjSet π (A : Set ι)) ⊆ S')
    {s : Fin (k + 1) → ι} (hs_inj : Function.Injective s)
    (hs_mem : ∀ j : Fin (k + 1), s j ∈ S₀)
    (hW : Module.finrank F (π (s (Fin.last k))) = 2)
    (Φ : (Fin k → π (s (Fin.last k))) ≃ₗ[F] V)
    (hΦ_diag : ∀ w : π (s (Fin.last k)), Φ (fun _ ↦ w) = (w : V))
    (hΦ_single_mem : ∀ (j : Fin k) (w : π (s (Fin.last k))),
      Φ (Pi.single j w) ∈ π (s j.castSucc))
    (hΦ_coord : ∀ (j : Fin k) (v : V), v ∈ π (s j.castSucc) ↔ ∀ l ≠ j, Φ.symm v l = 0)
    (k0 : Fin k)
    (hΦ_mem_diag : ∀ v : V, v ∈ π (s (Fin.last k)) ↔ ∀ j : Fin k, Φ.symm v j = Φ.symm v k0)
    (T : {r : ι // r ∉ S₀} → Fin k → Module.End F (π (s (Fin.last k))))
    (hT_zero : ∀ r : {r : ι // r ∉ S₀}, T r k0 = 1)
    (hT_mem : ∀ (r : {r : ι // r ∉ S₀}) (w : π (s (Fin.last k))),
      Φ (fun j ↦ T r j w) ∈ π r.val)
    (hT_repr : ∀ (r : {r : ι // r ∉ S₀}) (v : V),
      v ∈ π r.val → ∃ w : π (s (Fin.last k)), Φ.symm v = fun j ↦ T r j w)
    (TSubOneEquiv : {r : ι // r ∉ S₀} → ∀ (j : Fin k), j ≠ k0 →
      (π (s (Fin.last k)) ≃ₗ[F] π (s (Fin.last k))))
    (hTSubOne : ∀ r j hj w, TSubOneEquiv r j hj w = (T r j - 1) w)
    (a b : Fin k) (ha : a ≠ k0) (hb : b ≠ k0) (hab : a ≠ b) :
    ∃ ψ : E →ₐ[F] Module.End F (π (s (Fin.last k))),
      ∀ r : {r : ι // r ∉ S₀},
        (T r a - 1) * (TSubOneEquiv r b hb).symm.toLinearMap ∈ Set.range ψ := by
  classical
  let W := π (s (Fin.last k))
  let R := {r : ι // r ∉ S₀}
  let B : Finset (Fin k) := ((Finset.univ.erase k0).erase b).erase a
  let A : Finset ι := insert (s (Fin.last k)) (B.image (fun l : Fin k ↦ s l.castSucc))
  have hnot_in : s (Fin.last k) ∉ B.image (fun l : Fin k ↦ s l.castSucc) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro l _ hl; exact Fin.castSucc_ne_last l (hs_inj hl)
  have hAS₀ : A ⊆ S₀ := fun i hi ↦ by
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hs_mem _
    · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hi'; exact hs_mem _
  have hAc : A.card = k - 2 := by
    rw [Finset.card_insert_of_notMem hnot_in,
      Finset.card_image_of_injective _ (fun x y h ↦ Fin.castSucc_injective k (hs_inj h))]
    have hBcard : B.card = k - 3 := by
      rw [Finset.card_erase_of_mem
          (Finset.mem_erase.mpr ⟨hab, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩),
        Finset.card_erase_of_mem (Finset.mem_univ k0), Finset.card_univ, Fintype.card_fin]
      omega
    omega
  let q : V →ₗ[F] W × W :=
    LinearMap.prod
      (((LinearMap.proj a).comp Φ.symm.toLinearMap) -
        ((LinearMap.proj k0).comp Φ.symm.toLinearMap))
      (((LinearMap.proj b).comp Φ.symm.toLinearMap) -
        ((LinearMap.proj k0).comp Φ.symm.toLinearMap))
  have hq_surj : Function.Surjective q := fun ⟨u, w⟩ ↦
    ⟨Φ (Pi.single a u + Pi.single b w), by
      simp [q, Pi.single_eq_of_ne ha.symm, Pi.single_eq_of_ne hb.symm,
        Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hab.symm]⟩
  have hq_ker : LinearMap.ker q = ⨆ i ∈ (A : Set ι), π i := by
    ext v
    simp only [LinearMap.mem_ker, Prod.ext_iff, LinearMap.prod_apply, Function.prod_apply,
      LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.proj_apply, Prod.fst_zero,
      Prod.snd_zero, sub_eq_zero, q]
    constructor
    · rintro ⟨hva, hvb⟩
      let wv : W := Φ.symm v k0
      let f_diff : Fin k → W := fun l ↦ Φ.symm v l - wv
      have hdecomp : v = (wv : V) + ∑ l ∈ B, Φ (Pi.single l (f_diff l)) := by
        have h1 : f_diff = ∑ l : Fin k, Pi.single l (f_diff l) := by
          ext m; simp [Finset.sum_apply, Pi.single_apply]
        have h2 := congr_arg Φ h1
        rw [map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩),
          ← Finset.add_sum_erase _ _
            (Finset.mem_erase.mpr ⟨hab, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩⟩),
          show f_diff k0 = 0 from sub_self _, show f_diff b = 0 from sub_eq_zero.mpr hvb,
          show f_diff a = 0 from sub_eq_zero.mpr hva, Pi.single_zero, Pi.single_zero,
          Pi.single_zero, map_zero, zero_add, zero_add, zero_add] at h2
        have h3 : Φ f_diff = v - (wv : V) := by
          have : f_diff = Φ.symm v - (fun _ ↦ wv) := rfl
          rw [this, map_sub, Φ.apply_symm_apply, hΦ_diag]
        exact eq_add_of_sub_eq' (h3.symm.trans h2)
      rw [hdecomp]
      refine Submodule.add_mem _
        (Submodule.mem_iSup_of_mem (s (Fin.last k))
          (Submodule.mem_iSup_of_mem (Finset.mem_insert_self _ _) wv.property))
        (Submodule.sum_mem _ fun l hl ↦ Submodule.mem_iSup_of_mem (s l.castSucc)
          (Submodule.mem_iSup_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hl))
            (hΦ_single_mem l _)))
    · intro hv
      have hle : (⨆ i ∈ (A : Set ι), π i) ≤ LinearMap.ker q := by
        refine iSup₂_le fun i hi ↦ ?_
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · intro x hx; have hd := (hΦ_mem_diag x).mp hx
          exact Prod.ext (sub_eq_zero.mpr (hd a)) (sub_eq_zero.mpr (hd b))
        · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hi'
          have hla := (Finset.mem_erase.mp hl).1
          have hlb := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          have hl0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).2).1
          intro x hx; have hx' := (hΦ_coord l x).mp hx
          exact Prod.ext (by simp [q, hx' a hla.symm, hx' k0 hl0.symm])
            (by simp [q, hx' b hlb.symm, hx' k0 hl0.symm])
      have := hle hv
      exact ⟨sub_eq_zero.mp (congr_arg Prod.fst this), sub_eq_zero.mp (congr_arg Prod.snd this)⟩
  refine bgl_exists_algHom_of_proj hh hW (hproj A hAS₀ hAc) q hq_surj hq_ker
    (i₀ := s a.castSucc) (i₁ := s b.castSucc) (i₂ := s k0.castSucc)
    (by simp [A, B, hs_inj.eq_iff, Fin.castSucc_ne_last, Fin.castSucc_injective k |>.eq_iff])
    (by simp [A, B, hs_inj.eq_iff, Fin.castSucc_ne_last, Fin.castSucc_injective k |>.eq_iff])
    (by simp [A, B, hs_inj.eq_iff, Fin.castSucc_ne_last, Fin.castSucc_injective k |>.eq_iff])
    ?_ ?_ ?_ (fun r : R ↦ r.val) (fun r h ↦ r.property (hAS₀ h))
    (fun r ↦ (T r a - 1) * (TSubOneEquiv r b hb).symm.toLinearMap) ?_
  · ext ⟨u, w⟩; simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.inl_apply]
    exact ⟨fun ⟨v, hv, hqv⟩ ↦ ⟨Φ.symm v a, by
        have hv' := (hΦ_coord a v).mp hv
        have h1 : Φ.symm v a - Φ.symm v k0 = u := congr_arg Prod.fst hqv
        have h2 : Φ.symm v b - Φ.symm v k0 = w := congr_arg Prod.snd hqv
        rw [hv' k0 ha.symm, sub_zero] at h1
        rw [hv' b hab.symm, hv' k0 ha.symm, sub_zero] at h2
        exact Prod.ext h1 h2⟩,
      fun ⟨x, hx⟩ ↦ ⟨Φ (Pi.single a x), hΦ_single_mem a _,
        by simpa [q, Pi.single_eq_of_ne ha.symm, Pi.single_eq_of_ne hab.symm] using hx⟩⟩
  · ext ⟨u, w⟩; simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.inr_apply]
    exact ⟨fun ⟨v, hv, hqv⟩ ↦ ⟨Φ.symm v b, by
        have hv' := (hΦ_coord b v).mp hv
        have h1 : Φ.symm v a - Φ.symm v k0 = u := congr_arg Prod.fst hqv
        have h2 : Φ.symm v b - Φ.symm v k0 = w := congr_arg Prod.snd hqv
        rw [hv' a hab, hv' k0 hb.symm, sub_zero] at h1
        rw [hv' k0 hb.symm, sub_zero] at h2
        exact Prod.ext h1 h2⟩,
      fun ⟨x, hx⟩ ↦ ⟨Φ (Pi.single b x), hΦ_single_mem b _,
        by simpa [q, Pi.single_eq_of_ne hb.symm, Pi.single_eq_of_ne hab] using hx⟩⟩
  · ext ⟨u, w⟩; simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.prod_apply,
      Function.prod_apply, LinearMap.id_apply]
    exact ⟨fun ⟨v, hv, hqv⟩ ↦ ⟨-(Φ.symm v k0), by
        have hv' := (hΦ_coord k0 v).mp hv
        have h1 : Φ.symm v a - Φ.symm v k0 = u := congr_arg Prod.fst hqv
        have h2 : Φ.symm v b - Φ.symm v k0 = w := congr_arg Prod.snd hqv
        rw [hv' a ha, zero_sub] at h1
        rw [hv' b hb, zero_sub] at h2
        exact Prod.ext h1 h2⟩,
      fun ⟨x, hx⟩ ↦ ⟨Φ (Pi.single k0 (-x)), hΦ_single_mem k0 _,
        by simpa [q, Pi.single_eq_of_ne ha, Pi.single_eq_of_ne hb] using hx⟩⟩
  · intro r; ext ⟨u, w⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.prod_apply,
      Function.prod_apply, LinearMap.id_apply]
    constructor
    · rintro ⟨v, hv, hqv⟩; obtain ⟨x, hx⟩ := hT_repr r v hv
      refine ⟨(T r b - 1) x, ?_⟩
      have h1 : Φ.symm v a - Φ.symm v k0 = (T r a - 1) x := by
        simpa [hT_zero] using congr_arg₂ (· - ·) (congr_fun hx a) (congr_fun hx k0)
      have h2 : Φ.symm v b - Φ.symm v k0 = (T r b - 1) x := by
        simpa [hT_zero] using congr_arg₂ (· - ·) (congr_fun hx b) (congr_fun hx k0)
      have h3 : ((T r a - 1) * (TSubOneEquiv r b hb).symm.toLinearMap) ((T r b - 1) x) =
          (T r a - 1) x := by
        rw [mul_apply_eq_comp, LinearEquiv.coe_toLinearMap,
          ← hTSubOne r b hb x, (TSubOneEquiv r b hb).symm_apply_apply]
      have hfst : Φ.symm v a - Φ.symm v k0 = u := congr_arg Prod.fst hqv
      have hsnd : Φ.symm v b - Φ.symm v k0 = w := congr_arg Prod.snd hqv
      exact Prod.ext (h3.trans (h1 ▸ hfst)) (h2 ▸ hsnd)
    · rintro ⟨y, hy⟩
      refine ⟨Φ (fun l ↦ T r l ((TSubOneEquiv r b hb).symm y)), hT_mem r _, ?_⟩
      have h2 : T r b ((TSubOneEquiv r b hb).symm y) - (TSubOneEquiv r b hb).symm y = y := by
        simpa [LinearMap.sub_apply, one_apply_eq_self] using
          (hTSubOne r b hb ((TSubOneEquiv r b hb).symm y)).symm.trans
            ((TSubOneEquiv r b hb).apply_symm_apply y)
      have h1 : T r a ((TSubOneEquiv r b hb).symm y) - (TSubOneEquiv r b hb).symm y =
          ((T r a - 1) * (TSubOneEquiv r b hb).symm.toLinearMap) y := rfl
      apply Prod.ext
      · change Φ.symm (Φ fun l ↦ T r l ((TSubOneEquiv r b hb).symm y)) a -
          Φ.symm (Φ fun l ↦ T r l ((TSubOneEquiv r b hb).symm y)) k0 = u
        rw [Φ.symm_apply_apply, hT_zero, one_apply_eq_self, h1]
        exact congr_arg Prod.fst hy
      · change Φ.symm (Φ fun l ↦ T r l ((TSubOneEquiv r b hb).symm y)) b -
          Φ.symm (Φ fun l ↦ T r l ((TSubOneEquiv r b hb).symm y)) k0 = w
        rw [Φ.symm_apply_apply, hT_zero, one_apply_eq_self, h2]
        exact congr_arg Prod.snd hy

private theorem bgl_spread_of_algHom {F E V ι : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] {k : ℕ} (hh : Module.finrank F E = 2)
    {π : ι → Submodule F V} {S₀ : Finset ι}
    {s : Fin (k + 1) → ι} (hs_range : ∀ i ∈ S₀, ∃ j : Fin (k + 1), s j = i)
    (hW : Module.finrank F (π (s (Fin.last k))) = 2)
    (w₀ : π (s (Fin.last k))) (hw₀ : w₀ ≠ 0)
    (Φ : (Fin k → π (s (Fin.last k))) ≃ₗ[F] V)
    (hΦ_diag : ∀ w : π (s (Fin.last k)), Φ (fun _ ↦ w) = (w : V))
    (hΦ_single_mem : ∀ (j : Fin k) (w : π (s (Fin.last k))),
      Φ (Pi.single j w) ∈ π (s j.castSucc))
    (hΦ_coord : ∀ (j : Fin k) (v : V), v ∈ π (s j.castSucc) ↔ ∀ l ≠ j, Φ.symm v l = 0)
    (k0 : Fin k)
    (T : {r : ι // r ∉ S₀} → Fin k → Module.End F (π (s (Fin.last k))))
    (hT_zero : ∀ r : {r : ι // r ∉ S₀}, T r k0 = 1)
    (hT_mem : ∀ (r : {r : ι // r ∉ S₀}) (w : π (s (Fin.last k))),
      Φ (fun j ↦ T r j w) ∈ π r.val)
    (hT_repr : ∀ (r : {r : ι // r ∉ S₀}) (v : V),
      v ∈ π r.val → ∃ w : π (s (Fin.last k)), Φ.symm v = fun j ↦ T r j w)
    (ψ : E →ₐ[F] Module.End F (π (s (Fin.last k))))
    (hψ : ∀ (r : {r : ι // r ∉ S₀}) (j : Fin k), T r j ∈ Set.range ψ) :
    ∃ S : Set (Submodule F V), IsDesarguesianSpread E k S ∧ Set.range π ⊆ S := by
  classical
  let W := π (s (Fin.last k))
  let R := {r : ι // r ∉ S₀}
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional F W := Module.finite_of_finrank_pos (hW ▸ Nat.zero_lt_two)
  let eW_lin : E →ₗ[F] W :=
    { toFun := fun α ↦ ψ α w₀
      map_add' := fun α β ↦ by simp
      map_smul' := fun c α ↦ by simp }
  have heW_inj : Function.Injective eW_lin :=
    (injective_iff_map_eq_zero eW_lin).mpr fun α hα ↦ by
    by_contra hα0
    have : w₀ = 0 := by
      have := congr_arg (ψ α⁻¹) hα
      simpa [eW_lin, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel₀ hα0] using this
    exact hw₀ this
  let eW : E ≃ₗ[F] W := LinearEquiv.ofBijective eW_lin
    ⟨heW_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hh.trans hW.symm)).mp heW_inj⟩
  let e : (Fin k → E) ≃ₗ[F] V := (LinearEquiv.piCongrRight (fun _ : Fin k ↦ eW)).trans Φ
  refine ⟨(Submodule.map e.toLinearMap) '' stdDesarguesianSpread F E k,
    (isDesarguesianSpread_iff E).mpr ⟨e, rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  by_cases hi : i ∈ S₀
  · obtain ⟨j, rfl⟩ := hs_range i hi
    refine Fin.lastCases ?_ (fun m ↦ ?_) j
    · refine ⟨(Submodule.span E {fun _ : Fin k ↦ (1 : E)}).restrictScalars F,
        mem_stdDesarguesianSpread.mpr ⟨_, fun h ↦ one_ne_zero (congr_fun h k0), rfl⟩, ?_⟩
      ext v; simp only [Submodule.mem_map, Submodule.restrictScalars_mem,
        Submodule.mem_span_singleton]
      constructor
      · rintro ⟨_, ⟨α, rfl⟩, rfl⟩
        have h1 : (fun _ : Fin k ↦ eW (α * 1)) = fun _ ↦ eW α := by simp
        change Φ (fun _ ↦ eW (α * 1)) ∈ W
        rw [h1, hΦ_diag]; exact (eW α).property
      · intro hv
        refine ⟨eW.symm ⟨v, hv⟩ • (fun _ ↦ 1), ⟨eW.symm ⟨v, hv⟩, rfl⟩, ?_⟩
        change Φ (fun _ ↦ eW (eW.symm ⟨v, hv⟩ * 1)) = v
        rw [mul_one, eW.apply_symm_apply, hΦ_diag]
    · have hne_single : (Pi.single m (1 : E) : Fin k → E) ≠ 0 := fun h ↦ by
        have h' := congr_fun h m
        simp only [Pi.single_eq_same, Pi.zero_apply] at h'
        exact one_ne_zero h'
      refine ⟨(Submodule.span E {(Pi.single m (1 : E) : Fin k → E)}).restrictScalars F,
        mem_stdDesarguesianSpread.mpr ⟨Pi.single m (1 : E), hne_single, rfl⟩, ?_⟩
      ext v; simp only [Submodule.mem_map, Submodule.restrictScalars_mem,
        Submodule.mem_span_singleton]
      constructor
      · rintro ⟨_, ⟨α, rfl⟩, rfl⟩
        have h1 : (fun l ↦ eW ((α • Pi.single m (1 : E)) l)) = Pi.single m (eW α) := by
          ext l; by_cases hlm : l = m
          · subst hlm; simp
          · simp [Pi.single_eq_of_ne hlm]
        change Φ (fun l ↦ eW ((α • Pi.single m (1 : E)) l)) ∈ π (s m.castSucc)
        rw [h1]; exact hΦ_single_mem m _
      · intro hv
        let α : E := eW.symm (Φ.symm v m)
        refine ⟨α • Pi.single m 1, ⟨α, rfl⟩, ?_⟩
        have h1 : (fun l ↦ eW ((α • Pi.single m (1 : E)) l)) = Φ.symm v := by
          ext l; by_cases hlm : l = m
          · subst hlm; simp [α]
          · simp [Pi.single_eq_of_ne hlm, (hΦ_coord m v).mp hv l hlm]
        change Φ (fun l ↦ eW ((α • Pi.single m (1 : E)) l)) = v
        rw [h1, Φ.apply_symm_apply]
  · let r : R := ⟨i, hi⟩
    choose α hα using fun j : Fin k ↦ hψ r j
    refine ⟨(Submodule.span E {α}).restrictScalars F,
      mem_stdDesarguesianSpread.mpr ⟨α, fun h ↦ by
        have h0 : α k0 = 0 := congr_fun h k0
        have h1 := hα k0; rw [h0, map_zero, hT_zero] at h1
        exact hw₀ (LinearMap.congr_fun h1.symm w₀), rfl⟩, ?_⟩
    ext v; simp only [Submodule.mem_map, Submodule.restrictScalars_mem,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨_, ⟨β, rfl⟩, rfl⟩
      have h1 : (fun j ↦ eW (β * α j)) = fun j ↦ T r j (eW β) := funext fun j ↦ by
        change ψ (β * α j) w₀ = T r j (ψ β w₀)
        rw [mul_comm, map_mul, mul_apply_eq_comp, hα j]
      change Φ (fun j ↦ eW (β * α j)) ∈ π r.val; rw [h1]; exact hT_mem r (eW β)
    · intro hv; obtain ⟨w, hw⟩ := hT_repr r v hv
      let β : E := eW.symm w
      refine ⟨β • α, ⟨β, rfl⟩, ?_⟩
      have h1 : (fun j ↦ eW (β * α j)) = Φ.symm v := funext fun j ↦ by
        rw [hw]; change ψ (β * α j) w₀ = T r j w
        rw [mul_comm, map_mul, mul_apply_eq_comp, hα j]
        change T r j (eW (eW.symm w)) = T r j w
        rw [eW.apply_symm_apply]
      change Φ (fun j ↦ eW (β * α j)) = v; rw [h1, Φ.apply_symm_apply]

private theorem bgl_coord_pair {F E W R : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup W] [Module F W]
    (hh : Module.finrank F E = 2) (hW : Module.finrank F W = 2)
    (w₀ : W) (hw₀ : w₀ ≠ 0)
    (Ta Tb : R → Module.End F W)
    (hTa_inj : ∀ r : R, Function.Injective (Ta r))
    (hTb_inj : ∀ r : R, Function.Injective (Tb r))
    (hTa_ne : ∀ r₁ r₂ : R, r₁ ≠ r₂ → Ta r₁ ≠ Ta r₂)
    (TbEquiv TbSubOneEquiv : R → (W ≃ₗ[F] W))
    (hTbEquiv : ∀ r w, TbEquiv r w = Tb r w)
    (hTbSubOne : ∀ r w, TbSubOneEquiv r w = (Tb r - 1) w)
    (ψa ψb : E →ₐ[F] Module.End F W)
    (hψa : ∀ r : R, Ta r ∈ Set.range ψa)
    (hψb : ∀ r : R, Tb r ∈ Set.range ψb)
    (hne : Set.range ψa ≠ Set.range ψb)
    (hproj_ratio : ∃ ψ₃ : E →ₐ[F] Module.End F W,
      ∀ r : R, Ta r * (TbEquiv r).symm.toLinearMap ∈ Set.range ψ₃)
    (hproj_shift : ∃ ψ₄ : E →ₐ[F] Module.End F W,
      ∀ r : R, (Ta r - 1) * (TbSubOneEquiv r).symm.toLinearMap ∈ Set.range ψ₄)
    (hra_ex : ∃ r₁ : R, ¬ bglIsScalar (Ta r₁))
    (hrb_ex : ∃ r₂ : R, ¬ bglIsScalar (Tb r₂)) :
    (∀ r : R, bglIsScalar (Ta r) ↔ bglIsScalar (Tb r)) ∧
      ∀ r₁ r₂ : R, ¬ bglIsScalar (Ta r₁) → ¬ bglIsScalar (Ta r₂) → r₁ = r₂ := by
  obtain ⟨ra, hra⟩ := hra_ex
  obtain ⟨rb, hrb⟩ := hrb_ex
  obtain ⟨ψ₃, hψ₃⟩ := hproj_ratio
  obtain ⟨ψ₄, hψ₄⟩ := hproj_shift
  have hmul_inv : ∀ r : R, (TbEquiv r).symm.toLinearMap * Tb r = 1 := fun r ↦
    LinearMap.ext fun w ↦ by
      rw [mul_apply_eq_comp, LinearEquiv.coe_toLinearMap,
        ← hTbEquiv r w, (TbEquiv r).symm_apply_apply, one_apply_eq_self]
  have hiff : ∀ r : R, bglIsScalar (Ta r) ↔ bglIsScalar (Tb r) := fun r ↦ by
    constructor
    · rintro ⟨c, hc⟩; by_contra hnsb
      have hc0 : c ≠ 0 := fun h0 ↦ hw₀ (hTa_inj r (by simp [hc, h0]))
      obtain ⟨β, hβ⟩ := hψb r
      have hβ0 : β ≠ 0 := fun h ↦ hnsb ⟨0, by rw [← hβ, h, map_zero, zero_smul]⟩
      have hinv_eq : (TbEquiv r).symm.toLinearMap = ψb β⁻¹ := LinearMap.ext fun w ↦ by
        apply (TbEquiv r).injective
        rw [LinearEquiv.coe_toLinearMap, (TbEquiv r).apply_symm_apply, hTbEquiv]
        rw [← hβ, ← mul_apply_eq_comp, ← map_mul,
          mul_inv_cancel₀ hβ0, map_one, one_apply_eq_self]
      have hmem_both : Ta r * (TbEquiv r).symm.toLinearMap ∈ Set.range ψb := by
        rw [hc, hinv_eq]
        exact ⟨algebraMap F E c * β⁻¹, by
          rw [map_mul, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
            one_mul]⟩
      have hns_prod : ¬ ∃ d : F, Ta r * (TbEquiv r).symm.toLinearMap = d • 1 := by
        rintro ⟨d, hd⟩; apply hnsb; refine ⟨d⁻¹ * c, ?_⟩
        have h1 := congr_arg (· * Tb r) hd
        rw [mul_assoc, hmul_inv r, mul_one, hc, smul_mul_assoc, one_mul] at h1
        have hd0 : d ≠ 0 := fun h0 ↦ by
          rw [h0, zero_smul] at h1
          exact hc0 ((smul_eq_zero.mp h1).resolve_right (bgl_one_ne_zero hW))
        have h2 := congr_arg (d⁻¹ • ·) h1.symm
        simpa [smul_smul, inv_mul_cancel₀ hd0] using h2
      have hK3 : Set.range ψ₃ = Set.range ψb :=
        range_eq_of_mem_nonscalar_algHom hh hW ψ₃ ψb (hψ₃ r) hmem_both hns_prod
      have hra_in : Ta ra ∈ Set.range ψb := by
        obtain ⟨γ, hγ⟩ := hK3 ▸ hψ₃ ra; obtain ⟨δ, hδ⟩ := hψb ra
        exact ⟨γ * δ, by rw [map_mul, hγ, hδ, mul_assoc, hmul_inv ra, mul_one]⟩
      exact hne (range_eq_of_mem_nonscalar_algHom hh hW ψa ψb (hψa ra) hra_in hra)
    · rintro ⟨c, hc⟩; by_contra hnsa
      have hc0 : c ≠ 0 := fun h0 ↦ hw₀ (hTb_inj r (by simp [hc, h0]))
      have hinv_eq : (TbEquiv r).symm.toLinearMap = c⁻¹ • (1 : Module.End F W) :=
        LinearMap.ext fun w ↦ by
          apply (TbEquiv r).injective
          rw [LinearEquiv.coe_toLinearMap, (TbEquiv r).apply_symm_apply, hTbEquiv]
          rw [hc, LinearMap.smul_apply, LinearMap.smul_apply, one_apply_eq_self,
            smul_smul, mul_inv_cancel₀ hc0, one_smul, one_apply_eq_self]
      obtain ⟨α, hα⟩ := hψa r
      have hmem_both : Ta r * (TbEquiv r).symm.toLinearMap ∈ Set.range ψa := by
        rw [hinv_eq, ← hα]
        exact ⟨α * algebraMap F E c⁻¹, by
          rw [map_mul, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]⟩
      have hns_prod : ¬ ∃ d : F, Ta r * (TbEquiv r).symm.toLinearMap = d • 1 := by
        rintro ⟨d, hd⟩; apply hnsa; refine ⟨c * d, ?_⟩
        rw [hinv_eq, mul_smul_comm, mul_one] at hd
        simpa [smul_smul, mul_inv_cancel₀ hc0] using congr_arg (c • ·) hd
      have hK3 : Set.range ψ₃ = Set.range ψa :=
        range_eq_of_mem_nonscalar_algHom hh hW ψ₃ ψa (hψ₃ r) hmem_both hns_prod
      have hrb_in : Tb rb ∈ Set.range ψa := by
        obtain ⟨γ, hγ⟩ := hK3 ▸ hψ₃ rb; obtain ⟨α', hα'⟩ := hψa rb
        have hγ0 : γ ≠ 0 := fun h ↦ by
          rw [h, map_zero] at hγ
          have h0 := congr_arg (· * Tb rb) hγ.symm
          rw [mul_assoc, hmul_inv rb, mul_one, zero_mul] at h0
          exact hw₀ (hTa_inj rb (by simp [h0]))
        refine ⟨γ⁻¹ * α', ?_⟩
        have h1 : ψa γ * Tb rb = ψa α' := by
          rw [hγ, mul_assoc, hmul_inv rb, mul_one, hα']
        have h2 := congr_arg (ψa γ⁻¹ * ·) h1
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hγ0, map_one, one_mul, ← map_mul] at h2
        exact h2.symm
      exact hne (range_eq_of_mem_nonscalar_algHom hh hW ψa ψb hrb_in (hψb rb) hrb)
  refine ⟨hiff, fun r₁ r₂ hr₁ hr₂ ↦ ?_⟩
  by_contra hne_r
  obtain ⟨α₁, hα₁⟩ := hψa r₁; obtain ⟨α₂, hα₂⟩ := hψa r₂
  obtain ⟨β₁, hβ₁⟩ := hψb r₁; obtain ⟨β₂, hβ₂⟩ := hψb r₂
  have hB₁ns : ¬ ∃ c : F, ψb β₁ = c • 1 := hβ₁.symm ▸ (hiff r₁).not.mp hr₁
  have hB₂ns : ¬ ∃ c : F, ψb β₂ = c • 1 := hβ₂.symm ▸ (hiff r₂).not.mp hr₂
  have hinv_b : ∀ (r : R) (β : E), ψb β = Tb r → β ≠ 0 →
      (TbEquiv r).symm.toLinearMap = ψb β⁻¹ := fun r β hβ hβ0 ↦
    LinearMap.ext fun w ↦ by
      apply (TbEquiv r).injective
      rw [LinearEquiv.coe_toLinearMap, (TbEquiv r).apply_symm_apply, hTbEquiv]
      rw [← hβ, ← mul_apply_eq_comp, ← map_mul,
        mul_inv_cancel₀ hβ0, map_one, one_apply_eq_self]
  have hinv_bm : ∀ (r : R) (β : E), ψb β = Tb r → β - 1 ≠ 0 →
      (TbSubOneEquiv r).symm.toLinearMap = ψb (β - 1)⁻¹ := fun r β hβ hβ0 ↦
    LinearMap.ext fun w ↦ by
      apply (TbSubOneEquiv r).injective
      rw [LinearEquiv.coe_toLinearMap, (TbSubOneEquiv r).apply_symm_apply, hTbSubOne]
      rw [← hβ, ← map_one ψb, ← map_sub,
        ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel₀ hβ0, map_one, one_apply_eq_self]
  have hβ₁0 : β₁ ≠ 0 := fun h ↦ hB₁ns ⟨0, by simp [h]⟩
  have hβ₂0 : β₂ ≠ 0 := fun h ↦ hB₂ns ⟨0, by simp [h]⟩
  have hβ₁m0 : β₁ - 1 ≠ 0 := fun h ↦ hB₁ns ⟨1, by rw [sub_eq_zero.mp h, map_one, one_smul]⟩
  have hβ₂m0 : β₂ - 1 ≠ 0 := fun h ↦ hB₂ns ⟨1, by rw [sub_eq_zero.mp h, map_one, one_smul]⟩
  have heq := eq_of_two_subfields_double_ratio hh hW hne (hα₁.symm ▸ hr₁) hB₁ns hB₂ns
    (by rw [hα₁, ← hinv_b r₁ β₁ hβ₁ hβ₁0]; exact hψ₃ r₁)
    (by rw [hα₂, ← hinv_b r₂ β₂ hβ₂ hβ₂0]; exact hψ₃ r₂)
    (by rw [map_sub, map_one, hα₁, ← hinv_bm r₁ β₁ hβ₁ hβ₁m0]; exact hψ₄ r₁)
    (by rw [map_sub, map_one, hα₂, ← hinv_bm r₂ β₂ hβ₂ hβ₂m0]; exact hψ₄ r₂)
  rw [hα₁, hα₂] at heq
  exact hTa_ne r₁ r₂ hne_r heq.symm

/-- **Line-pseudo-arc spread obstruction bound**:
Let `F` be a finite field, `E / F` a quadratic extension (`Module.finrank F E = 2`), `3 ≤ k`, and
`π : ι → Submodule F V` a pseudo-arc of lines of parameter `k`. Suppose there exists a
`(k + 1)`-element subset `S₀ ⊆ ι` such that every `(k - 2)`-subset projection of `π` from `S₀`
lies in a Desarguesian spread modeled on `Fin 2 → E`. If `π` is *not* contained in a Desarguesian
spread modeled on `Fin k → E`, then `Fintype.card ι ≤ Nat.card F + k`, and when `Nat.card F` is
odd, `Fintype.card ι ≤ Nat.card F + k - 1`. -/
theorem card_le_of_not_subsetDesarguesianSpread_line_pseudoArc
    {F E V ι : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Fintype ι]
    {k : ℕ} (hh : Module.finrank F E = 2) (hk : 3 ≤ k)
    {π : ι → Submodule F V} (hπ : IsPseudoArc 2 k π)
    (S₀ : Finset ι) (hS₀ : S₀.card = k + 1)
    (hproj : ∀ A : Finset ι, A ⊆ S₀ → A.card = k - 2 →
      ∃ S' : Set (Submodule F (V ⧸ (⨆ i ∈ (A : Set ι), π i))),
        IsDesarguesianSpread E 2 S' ∧ Set.range (projSystemProjSet π (A : Set ι)) ⊆ S')
    (hnot : ¬ ∃ S : Set (Submodule F V), IsDesarguesianSpread E k S ∧ Set.range π ⊆ S) :
    Fintype.card ι ≤ Nat.card F + k ∧
      (Odd (Nat.card F) → Fintype.card ι ≤ Nat.card F + k - 1) := by
  classical
  obtain ⟨hV, hdim, _, _⟩ := isPseudoArc_iff.mp hπ
  have : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  let eS : Fin (k + 1) ≃ S₀ := (Fintype.equivFinOfCardEq (by simp [hS₀])).symm
  let s : Fin (k + 1) → ι := fun j ↦ (eS j).val
  have hs_inj : Function.Injective s := fun a b h ↦ eS.injective (Subtype.ext h)
  have hs_mem : ∀ j : Fin (k + 1), s j ∈ S₀ := fun j ↦ (eS j).property
  have hs_range : ∀ i ∈ S₀, ∃ j : Fin (k + 1), s j = i := fun i hi ↦
    ⟨eS.symm ⟨i, hi⟩, congr_arg Subtype.val (eS.apply_symm_apply ⟨i, hi⟩)⟩
  let W := π (s (Fin.last k))
  have hW : Module.finrank F W = 2 := hdim _
  have : FiniteDimensional F W := Module.finite_of_finrank_pos (by omega)
  obtain ⟨w₀, hw₀⟩ := bgl_exists_ne_zero hW
  let e₀_lin : (∀ j : Fin k, π (s j.castSucc)) →ₗ[F] V :=
    { toFun := fun f ↦ ∑ j : Fin k, (f j : V)
      map_add' := fun f g ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by simp [Finset.smul_sum] }
  have he₀_inj : Function.Injective e₀_lin := (injective_iff_map_eq_zero e₀_lin).mpr fun f hf ↦ by
    let sk : Finset ι := Finset.univ.image (fun j : Fin k ↦ s j.castSucc)
    have hsk_card : sk.card = k := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ Fin.castSucc_injective k (hs_inj h)),
        Finset.card_univ, Fintype.card_fin]
    let v : ι → V := fun i ↦ if h : ∃ j : Fin k, s j.castSucc = i then (f h.choose : V) else 0
    have hv_eq : ∀ j : Fin k, v (s j.castSucc) = (f j : V) := fun j ↦ by
      have hex : ∃ l : Fin k, s l.castSucc = s j.castSucc := ⟨j, rfl⟩
      have hch : hex.choose = j := Fin.castSucc_injective k (hs_inj hex.choose_spec)
      dsimp only [v]
      rw [dite_eq_left hex]
      exact congrArg (fun l : Fin k ↦ (f l : V)) hch
    have hv_mem : ∀ i ∈ sk, v i ∈ π i := fun i hi ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      rw [hv_eq j]
      exact (f j).property
    have hv_sum : ∑ i ∈ sk, v i = 0 := by
      rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castSucc_injective k (hs_inj h))]
      convert hf using 1
      exact Finset.sum_congr rfl fun j _ ↦ hv_eq j
    have hall := bgl_sum_eq_zero_of_pseudoArc hπ hsk_card hv_mem hv_sum
    funext j; apply Subtype.ext
    have hj := hall (s j.castSucc) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    rw [hv_eq j] at hj
    exact hj
  have he₀_dim : Module.finrank F (∀ j : Fin k, π (s j.castSucc)) = Module.finrank F V := by
    rw [Module.finrank_pi_fintype, hV]; simp [hdim]
  let e₀ : (∀ j : Fin k, π (s j.castSucc)) ≃ₗ[F] V := LinearEquiv.ofBijective e₀_lin
    ⟨he₀_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he₀_dim).mp he₀_inj⟩
  let p (j : Fin k) : W →ₗ[F] π (s j.castSucc) :=
    (LinearMap.proj j).comp (e₀.symm.toLinearMap.comp W.subtype)
  have hp_inj : ∀ j : Fin k, Function.Injective (p j) := fun j ↦
    (injective_iff_map_eq_zero (p j)).mpr fun w hw ↦ by
      let sj : Finset ι := insert (s (Fin.last k))
        ((Finset.univ.erase j).image (fun l : Fin k ↦ s l.castSucc))
      have hnot_in : s (Fin.last k) ∉ (Finset.univ.erase j).image (fun l : Fin k ↦ s l.castSucc)
        := by
        intro h
        obtain ⟨l, _, hl⟩ := Finset.mem_image.mp h
        exact Fin.castSucc_ne_last l (hs_inj hl)
      have hsj_card : sj.card = k := by
        rw [Finset.card_insert_of_notMem hnot_in,
          Finset.card_image_of_injective _ (fun a b h ↦ Fin.castSucc_injective k (hs_inj h)),
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; omega
      have hw_sum : (w : V) = ∑ l ∈ Finset.univ.erase j, (e₀.symm (w : V) l : V) := by
        have h1 : (w : V) = ∑ l : Fin k, (e₀.symm (w : V) l : V) :=
          (e₀.apply_symm_apply (w : V)).symm
        nth_rw 1 [h1]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
          show (e₀.symm (w : V) j : V) = 0 from congr_arg Subtype.val hw, zero_add]
      have hw_mem : (w : V) ∈ ⨆ i ∈ sj.erase (s (Fin.last k)), π i := by
        rw [hw_sum]
        refine Submodule.sum_mem _ fun l hl ↦ Submodule.mem_iSup_of_mem (s l.castSucc) ?_
        rw [Finset.erase_insert hnot_in]
        exact Submodule.mem_iSup_of_mem (Finset.mem_image_of_mem _ hl) (e₀.symm (w : V) l).property
      exact Subtype.ext (Submodule.disjoint_def.mp
        (bgl_disjoint_iSup_of_pseudoArc hπ hsj_card (Finset.mem_insert_self _ _))
          (w : V) w.property hw_mem)
  let pEquiv (j : Fin k) : W ≃ₗ[F] π (s j.castSucc) := LinearEquiv.ofBijective (p j)
    ⟨hp_inj j, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hW.trans (hdim _).symm)).mp (hp_inj j)⟩
  let Φ : (Fin k → W) ≃ₗ[F] V := (LinearEquiv.piCongrRight pEquiv).trans e₀
  have hΦ_diag : ∀ w : W, Φ (fun _ ↦ w) = (w : V) := fun w ↦ e₀.apply_symm_apply (w : V)
  have hΦ_single : ∀ (j : Fin k) (w : W), Φ (Pi.single j w) = (pEquiv j w : V) := fun j w ↦ by
    change ∑ l : Fin k, (pEquiv l ((Pi.single j w : Fin k → W) l) : V) = (pEquiv j w : V)
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; simp [Pi.single_eq_of_ne hlj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hΦ_single_mem : ∀ (j : Fin k) (w : W), Φ (Pi.single j w) ∈ π (s j.castSucc) :=
    fun j w ↦ by rw [hΦ_single]; exact (pEquiv j w).property
  have hΦ_coord : ∀ (j : Fin k) (v : V), v ∈ π (s j.castSucc) ↔ ∀ l ≠ j, Φ.symm v l = 0 :=
    fun j v ↦ ⟨fun hv l hlj ↦ by
      have hv_eq : Φ (Pi.single j ((pEquiv j).symm ⟨v, hv⟩)) = v := by
        rw [hΦ_single, (pEquiv j).apply_symm_apply]
      have hsym : Φ.symm v = Pi.single j ((pEquiv j).symm ⟨v, hv⟩) :=
        Φ.injective (by rw [Φ.apply_symm_apply, hv_eq])
      rw [hsym, Pi.single_eq_of_ne hlj],
    fun hv ↦ by
      have hsym : Φ.symm v = Pi.single j (Φ.symm v j) := by
        ext l; by_cases hlj : l = j
        · subst hlj; simp
        · simp [Pi.single_eq_of_ne hlj, hv l hlj]
      have : v = Φ (Pi.single j (Φ.symm v j)) := by rw [← hsym, Φ.apply_symm_apply]
      rw [this, hΦ_single]; exact (pEquiv j _).property⟩
  let k0 : Fin k := ⟨0, by omega⟩
  have hΦ_mem_diag : ∀ v : V, v ∈ W ↔ ∀ j : Fin k, Φ.symm v j = Φ.symm v k0 := fun v ↦
    ⟨fun hv j ↦ by
      have hsym : Φ.symm v = fun _ ↦ ⟨v, hv⟩ :=
        Φ.injective (by rw [Φ.apply_symm_apply, hΦ_diag])
      rw [hsym],
    fun hv ↦ by
      have hsym : Φ.symm v = fun _ ↦ Φ.symm v k0 := funext hv
      have : v = (Φ.symm v k0 : V) := by rw [← hΦ_diag, ← hsym, Φ.apply_symm_apply]
      rw [this]; exact (Φ.symm v k0).property⟩
  let R := {r : ι // r ∉ S₀}
  have hq_inj : ∀ (r : R) (j : Fin k),
      Function.Injective (fun v : π r.val ↦ Φ.symm (v : V) j) := fun r j v₁ v₂ h12 ↦ by
    dsimp only at h12
    have hv : Φ.symm ((v₁ - v₂ : π r.val) : V) j = 0 := by
      change Φ.symm ((v₁ : V) - (v₂ : V)) j = 0; rw [map_sub, Pi.sub_apply, h12, sub_self]
    let sr : Finset ι := insert r.val ((Finset.univ.erase j).image (fun l : Fin k ↦ s l.castSucc))
    have hnot_in : r.val ∉ (Finset.univ.erase j).image (fun l : Fin k ↦ s l.castSucc) := by
      intro h
      obtain ⟨l, _, hl⟩ := Finset.mem_image.mp h
      exact r.property (hl ▸ hs_mem l.castSucc)
    have hsr_card : sr.card = k := by
      rw [Finset.card_insert_of_notMem hnot_in,
        Finset.card_image_of_injective _ (fun a b h ↦ Fin.castSucc_injective k (hs_inj h)),
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; omega
    have hmem : ((v₁ - v₂ : π r.val) : V) ∈ ⨆ i ∈ sr.erase r.val, π i := by
      have hdecomp : ((v₁ - v₂ : π r.val) : V) =
          ∑ l ∈ Finset.univ.erase j, Φ (Pi.single l (Φ.symm ((v₁ - v₂ : π r.val) : V) l)) := by
        have h1 : Φ.symm ((v₁ - v₂ : π r.val) : V) =
            ∑ l : Fin k, Pi.single l (Φ.symm ((v₁ - v₂ : π r.val) : V) l) := by
          ext m; simp [Finset.sum_apply, Pi.single_apply]
        have h2 := congr_arg Φ h1
        rw [Φ.apply_symm_apply, map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
          hv, Pi.single_zero, map_zero, zero_add] at h2; exact h2
      rw [hdecomp]
      refine Submodule.sum_mem _ fun l hl ↦ Submodule.mem_iSup_of_mem (s l.castSucc) ?_
      rw [Finset.erase_insert hnot_in]
      exact Submodule.mem_iSup_of_mem (Finset.mem_image_of_mem _ hl) (hΦ_single_mem l _)
    exact sub_eq_zero.mp (Subtype.ext (Submodule.disjoint_def.mp
      (bgl_disjoint_iSup_of_pseudoArc hπ hsr_card (Finset.mem_insert_self _ _))
      ((v₁ - v₂ : π r.val) : V) (v₁ - v₂).property hmem))
  let q₀Equiv (r : R) : π r.val ≃ₗ[F] W :=
    let q₀_lin : π r.val →ₗ[F] W :=
        (LinearMap.proj k0).comp (Φ.symm.toLinearMap.comp (π r.val).subtype)
    LinearEquiv.ofBijective q₀_lin
      ⟨hq_inj r k0, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        ((hdim r.val).trans hW.symm)).mp (hq_inj r k0)⟩
  let T (r : R) (j : Fin k) : Module.End F W :=
    (LinearMap.proj j).comp
      (Φ.symm.toLinearMap.comp ((π r.val).subtype.comp (q₀Equiv r).symm.toLinearMap))
  have hT_zero : ∀ r : R, T r k0 = 1 := fun r ↦ LinearMap.ext fun w ↦
    (q₀Equiv r).apply_symm_apply w
  have hT_mem : ∀ (r : R) (w : W), Φ (fun j ↦ T r j w) ∈ π r.val := fun r w ↦ by
    have : (fun j ↦ T r j w) = Φ.symm (((q₀Equiv r).symm w : π r.val) : V) := rfl
    rw [this, Φ.apply_symm_apply]; exact ((q₀Equiv r).symm w).property
  have hT_repr : ∀ (r : R) (v : V), v ∈ π r.val → ∃ w : W, Φ.symm v = fun j ↦ T r j w :=
    fun r v hv ↦ ⟨q₀Equiv r ⟨v, hv⟩, funext fun j ↦ by
      change Φ.symm v j = Φ.symm (((q₀Equiv r).symm (q₀Equiv r ⟨v, hv⟩) : π r.val) : V) j
      rw [(q₀Equiv r).symm_apply_apply]⟩
  have hT_inj : ∀ (r : R) (j : Fin k), Function.Injective (T r j) := fun r j w₁ w₂ h ↦
    (q₀Equiv r).symm.injective (hq_inj r j h)
  let TEquiv (r : R) (j : Fin k) : W ≃ₗ[F] W := LinearEquiv.ofBijective (T r j)
    ⟨hT_inj r j, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp (hT_inj r j)⟩
  have hT_diff_zero : ∀ (r : R) (i₂ : ι) (hi₂ : i₂ ≠ r.val)
      (hi₂_not : i₂ ∉ Finset.univ.image (fun l : Fin k ↦ s l.castSucc))
      (j : Fin k) (hj : j ≠ k0) (w : W) (f₂ : Fin k → W)
      (hf₂_mem : Φ f₂ ∈ π i₂) (hf₂_0 : f₂ k0 = w) (hf₂_j : f₂ j = T r j w), w = 0 :=
    fun r i₂ hi₂ hi₂_not j hj w f₂ hf₂_mem hf₂_0 hf₂_j ↦ by
      let B : Finset (Fin k) := (Finset.univ.erase k0).erase j
      let s' : Finset ι := insert r.val (insert i₂ (B.image (fun l : Fin k ↦ s l.castSucc)))
      have hnot1 : i₂ ∉ B.image (fun l : Fin k ↦ s l.castSucc) := fun h ↦ by
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp h
        exact hi₂_not (Finset.mem_image_of_mem _ (Finset.mem_univ l))
      have hnot2 : r.val ∉ insert i₂ (B.image (fun l : Fin k ↦ s l.castSucc)) := by
        simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
        exact ⟨hi₂.symm, fun l _ hl ↦ r.property (hl ▸ hs_mem _)⟩
      have hs'_card : s'.card = k := by
        rw [Finset.card_insert_of_notMem hnot2, Finset.card_insert_of_notMem hnot1,
          Finset.card_image_of_injective _ (fun a b h ↦ Fin.castSucc_injective k (hs_inj h)),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩),
          Finset.card_erase_of_mem (Finset.mem_univ k0), Finset.card_univ, Fintype.card_fin]; omega
      let f_diff : Fin k → W := fun l ↦ T r l w - f₂ l
      have hdecomp : Φ (fun l ↦ T r l w) - Φ f₂ = ∑ l ∈ B, Φ (Pi.single l (f_diff l)) := by
        have h1 : f_diff = ∑ l : Fin k, Pi.single l (f_diff l) := by
          ext m; simp [Finset.sum_apply, Pi.single_apply]
        have h2 := congr_arg Φ h1
        rw [map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩),
          show f_diff k0 = 0 by simp [f_diff, hT_zero, hf₂_0],
          show f_diff j = 0 by simp [f_diff, hf₂_j],
          Pi.single_zero, Pi.single_zero, map_zero, zero_add, zero_add] at h2
        have hsub : f_diff = (fun l ↦ T r l w) - f₂ := rfl
        rw [hsub, map_sub] at h2
        exact h2
      have hmem : Φ (fun l ↦ T r l w) ∈ ⨆ i ∈ s'.erase r.val, π i := by
        rw [eq_add_of_sub_eq' hdecomp, Finset.erase_insert hnot2]
        refine Submodule.add_mem _
          (Submodule.mem_iSup_of_mem i₂
            (Submodule.mem_iSup_of_mem (Finset.mem_insert_self _ _) hf₂_mem))
          (Submodule.sum_mem _ fun l hl ↦ Submodule.mem_iSup_of_mem (s l.castSucc)
            (Submodule.mem_iSup_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hl))
              (hΦ_single_mem l _)))
      have hzero := Submodule.disjoint_def.mp
        (bgl_disjoint_iSup_of_pseudoArc hπ hs'_card (Finset.mem_insert_self _ _)) _
        (hT_mem r w) hmem
      simpa [hT_zero] using congr_fun (Φ.injective (hzero.trans (map_zero Φ).symm)) k0
  have hT_sub_one_inj : ∀ (r : R) (j : Fin k), j ≠ k0 →
      Function.Injective (T r j - (1 : Module.End F W)) := fun r j hj ↦
    (injective_iff_map_eq_zero _).mpr fun w hw ↦
      hT_diff_zero r (s (Fin.last k)) (fun h ↦ r.property (h ▸ hs_mem _))
        (by simp [hs_inj.eq_iff, Fin.castSucc_ne_last]) j hj w (fun _ ↦ w)
        (by rw [hΦ_diag]; exact w.property) rfl (sub_eq_zero.mp hw).symm
  let TSubOneEquiv (r : R) (j : Fin k) (hj : j ≠ k0) : W ≃ₗ[F] W :=
    LinearEquiv.ofBijective (T r j - 1)
      ⟨hT_sub_one_inj r j hj,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp (hT_sub_one_inj r j hj)⟩
  have hT_ne_of_ne : ∀ (r₁ r₂ : R), r₁ ≠ r₂ → ∀ (j : Fin k), j ≠ k0 → T r₁ j ≠ T r₂ j :=
    fun r₁ r₂ hne j hj heq ↦ hw₀ <|
      hT_diff_zero r₁ r₂.val (fun h ↦ hne (Subtype.ext h.symm))
        (by simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
            intro l hl; exact r₂.property (hl ▸ hs_mem _))
        j hj w₀ (fun l ↦ T r₂ l w₀) (hT_mem r₂ w₀) (by simp [hT_zero]) (by simp [heq])
  have hproj_ratio : ∀ (a b : Fin k), a ≠ b →
      ∃ ψ : E →ₐ[F] Module.End F W,
        ∀ r : R, T r a * (TEquiv r b).symm.toLinearMap ∈ Set.range ψ := fun a b hab ↦
    bgl_proj_ratio hh hk hproj hs_inj hs_mem hW Φ hΦ_diag hΦ_single_mem hΦ_coord k0 hΦ_mem_diag
      T TEquiv (fun _ _ _ ↦ rfl) hT_mem hT_repr a b hab
  have hproj_single : ∀ (a : Fin k), a ≠ k0 →
      ∃ ψ : E →ₐ[F] Module.End F W, ∀ r : R, T r a ∈ Set.range ψ := fun a ha ↦ by
    obtain ⟨ψ, hψ⟩ := hproj_ratio a k0 ha
    refine ⟨ψ, fun r ↦ ?_⟩
    have hinv1 : (TEquiv r k0).symm.toLinearMap = 1 := LinearMap.ext fun w ↦ by
      apply (TEquiv r k0).injective
      rw [LinearEquiv.coe_toLinearMap, (TEquiv r k0).apply_symm_apply]
      change w = T r k0 w
      rw [hT_zero, one_apply_eq_self]
    simpa [hinv1] using hψ r
  have hproj_shift : ∀ (a b : Fin k) (_ : a ≠ k0) (hb : b ≠ k0), a ≠ b →
      ∃ ψ : E →ₐ[F] Module.End F W,
        ∀ r : R, (T r a - 1) * (TSubOneEquiv r b hb).symm.toLinearMap ∈ Set.range ψ :=
    fun a b ha hb hab ↦
      bgl_proj_shift hh hk hproj hs_inj hs_mem hW Φ hΦ_diag hΦ_single_mem hΦ_coord k0 hΦ_mem_diag
        T hT_zero hT_mem hT_repr TSubOneEquiv (fun _ _ _ _ ↦ rfl) a b ha hb hab
  have hspread_of_algHom : ∀ ψ : E →ₐ[F] Module.End F W,
      (∀ (r : R) (j : Fin k), T r j ∈ Set.range ψ) →
      ∃ S : Set (Submodule F V), IsDesarguesianSpread E k S ∧ Set.range π ⊆ S :=
    fun ψ hψ ↦
      bgl_spread_of_algHom hh hs_range hW w₀ hw₀ Φ hΦ_diag hΦ_single_mem hΦ_coord k0
        T hT_zero hT_mem hT_repr ψ hψ
  choose ψ hψ using hproj_single
  have hcoord_pair : ∀ (a b : Fin k) (ha : a ≠ k0) (hb : b ≠ k0),
      Set.range (ψ a ha) ≠ Set.range (ψ b hb) →
      (∃ r₁ : R, ¬ bglIsScalar (T r₁ a)) → (∃ r₂ : R, ¬ bglIsScalar (T r₂ b)) →
      (∀ r : R, bglIsScalar (T r a) ↔ bglIsScalar (T r b)) ∧
        ∀ r₁ r₂ : R, ¬ bglIsScalar (T r₁ a) → ¬ bglIsScalar (T r₂ a) → r₁ = r₂ :=
    fun a b ha hb hne hra_ex hrb_ex ↦
      have hab : a ≠ b := fun h ↦ hne (by subst h; rfl)
      bgl_coord_pair hh hW w₀ hw₀ (fun r ↦ T r a) (fun r ↦ T r b)
        (fun r ↦ hT_inj r a) (fun r ↦ hT_inj r b) (fun r₁ r₂ hne_r ↦ hT_ne_of_ne r₁ r₂ hne_r a ha)
        (fun r ↦ TEquiv r b) (fun r ↦ TSubOneEquiv r b hb) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (ψ a ha) (ψ b hb) (hψ a ha) (hψ b hb) hne
        (hproj_ratio a b hab) (hproj_shift a b ha hb hab) hra_ex hrb_ex
  have hex_rstar : ∃ rstar : R, ∀ r : R, r ≠ rstar → ∀ j : Fin k, bglIsScalar (T r j) := by
    by_cases hall_sc : ∀ (j : Fin k) (r : R), bglIsScalar (T r j)
    · exfalso
      let eW : E ≃ₗ[F] W := LinearEquiv.ofFinrankEq E W (hh.trans hW.symm)
      let ψ₀ : E →ₐ[F] Module.End F W :=
        { toFun := fun α ↦ eW.toLinearMap.comp ((LinearMap.mulLeft F α).comp eW.symm.toLinearMap)
          map_one' := LinearMap.ext fun w ↦ by simp
          map_mul' := fun α β ↦ LinearMap.ext fun w ↦ by simp [LinearMap.mulLeft_apply]
          map_zero' := LinearMap.ext fun w ↦ by simp
          map_add' := fun α β ↦ LinearMap.ext fun w ↦ by simp [LinearMap.mulLeft_apply, add_mul]
          commutes' := fun c ↦ LinearMap.ext fun w ↦ by
            change eW (algebraMap F E c * eW.symm w) = c • w
            rw [← Algebra.smul_def, map_smul, eW.apply_symm_apply] }
      apply hnot; refine hspread_of_algHom ψ₀ fun r j ↦ ?_
      obtain ⟨c, hc⟩ := hall_sc j r
      exact ⟨algebraMap F E c, by rw [hc, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]⟩
    push Not at hall_sc; obtain ⟨a, ra, hra⟩ := hall_sc
    have ha : a ≠ k0 := fun h ↦ hra ⟨1, by rw [h, hT_zero, one_smul]⟩
    by_cases hsame : ∀ (b : Fin k) (hb : b ≠ k0),
        (∃ rb : R, ¬ bglIsScalar (T rb b)) → Set.range (ψ b hb) = Set.range (ψ a ha)
    · exfalso; apply hnot; refine hspread_of_algHom (ψ a ha) fun r j ↦ ?_
      by_cases hj : j = k0
      · exact ⟨1, by rw [hj, hT_zero, map_one]⟩
      · by_cases hsc : bglIsScalar (T r j)
        · obtain ⟨c, hc⟩ := hsc
          exact ⟨algebraMap F E c, by rw [hc, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]⟩
        · rw [← hsame j hj ⟨r, hsc⟩]; exact hψ j hj r
    push Not at hsame; obtain ⟨b, hb, ⟨rb, hrb⟩, hne_ba⟩ := hsame
    have hpair_ab := hcoord_pair a b ha hb hne_ba.symm ⟨ra, hra⟩ ⟨rb, hrb⟩
    refine ⟨ra, fun r hne_r j ↦ ?_⟩
    by_cases hj : j = k0
    · exact ⟨1, by rw [hj, hT_zero, one_smul]⟩
    · by_cases hj_all : ∀ s' : R, bglIsScalar (T s' j)
      · exact hj_all r
      push Not at hj_all; obtain ⟨rj, hrj⟩ := hj_all
      by_cases hja : Set.range (ψ j hj) = Set.range (ψ a ha)
      · have hpair_jb := hcoord_pair j b hj hb (hja ▸ hne_ba.symm) ⟨rj, hrj⟩ ⟨rb, hrb⟩
        have hra_j := (hpair_jb.1 ra).not.mpr ((hpair_ab.1 ra).not.mp hra)
        by_contra hr_j; exact hne_r (hpair_jb.2 r ra hr_j hra_j)
      · have hpair_ja := hcoord_pair j a hj ha hja ⟨rj, hrj⟩ ⟨ra, hra⟩
        have hra_j := (hpair_ja.1 ra).not.mpr hra
        by_contra hr_j; exact hne_r (hpair_ja.2 r ra hr_j hra_j)
  obtain ⟨rstar, hrstar⟩ := hex_rstar
  let I := {i : ι // i ≠ rstar.val}
  have hcard_I : Fintype.card I = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  let coeff (r : R) (hr : r ≠ rstar) (j : Fin k) : F := (hrstar r hr j).choose
  have hcoeff : ∀ (r : R) (hr : r ≠ rstar) (j : Fin k),
      T r j = coeff r hr j • (1 : Module.End F W) := fun r hr j ↦ (hrstar r hr j).choose_spec
  let vvec : I → (Fin k → F) := fun i ↦
    if h : i.val ∈ S₀ then
      Fin.lastCases (fun _ ↦ (1 : F)) (fun m ↦ Pi.single m 1) (eS.symm ⟨i.val, h⟩)
    else fun j ↦ coeff ⟨i.val, h⟩ (fun heq ↦ i.property (congr_arg Subtype.val heq)) j
  have hvvec_mem : ∀ (i : I) (c : F), Φ (fun j ↦ (c * vvec i j) • w₀) ∈ π i.val := fun i c ↦ by
    by_cases h : i.val ∈ S₀
    · simp only [vvec, dite_eq_left h]
      set idx := eS.symm ⟨i.val, h⟩
      rw [← show s idx = i.val from congr_arg Subtype.val (eS.apply_symm_apply ⟨i.val, h⟩)]
      refine Fin.lastCases ?_ (fun m ↦ ?_) idx
      · simp only [Fin.lastCases_last, mul_one, hΦ_diag]; exact Submodule.smul_mem _ c w₀.property
      · simp only [Fin.lastCases_castSucc]
        have h1 : (fun j ↦ (c * (Pi.single m (1 : F) : Fin k → F) j) • w₀) =
            Pi.single m (c • w₀) := funext fun j ↦ by
          by_cases hjm : j = m
          · subst hjm; simp
          · simp [Pi.single_eq_of_ne hjm]
        rw [h1, hΦ_single]; exact (pEquiv m _).property
    · simp only [vvec, dite_eq_right h]
      have h1 : (fun j ↦ (c * coeff ⟨i.val, h⟩ (fun heq ↦ i.property
          (congr_arg Subtype.val heq)) j) • w₀) =
          fun j ↦ T ⟨i.val, h⟩ j (c • w₀) := funext fun j ↦ by
        rw [hcoeff ⟨i.val, h⟩ (fun heq ↦ i.property (congr_arg Subtype.val heq)) j,
          LinearMap.smul_apply, one_apply_eq_self, smul_smul, mul_comm]
      rw [h1]; exact hT_mem ⟨i.val, h⟩ (c • w₀)
  have hvvec_ne : ∀ i : I, vvec i ≠ 0 := fun i h0 ↦ by
    by_cases h : i.val ∈ S₀
    · simp only [vvec, dite_eq_left h] at h0
      refine Fin.lastCases
        (fun h' ↦ (one_ne_zero : (1 : F) ≠ 0) (by simpa using congr_fun h' k0))
        (fun m h' ↦ (one_ne_zero : (1 : F) ≠ 0) (by simpa using congr_fun h' m))
        (eS.symm ⟨i.val, h⟩) h0
    · simp only [vvec, dite_eq_right h] at h0
      have hTk := hcoeff ⟨i.val, h⟩ (fun heq ↦ i.property (congr_arg Subtype.val heq)) k0
      have hk0 : coeff ⟨i.val, h⟩ (fun heq ↦ i.property (congr_arg Subtype.val heq)) k0 = 0 :=
        congr_fun h0 k0
      rw [hT_zero, hk0, zero_smul] at hTk
      exact hw₀ (LinearMap.congr_fun hTk w₀)
  have hvvec_li : ∀ (t : Finset I), t.card = k →
      ∀ c : I → F, (∑ i ∈ t, c i • vvec i = 0) → ∀ i ∈ t, c i = 0 := fun t ht c hsum ↦ by
    let ts : Finset ι := t.image Subtype.val
    have hts_card : ts.card = k := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, ht]
    let u : ι → V := fun x ↦
      if hx : ∃ i : I, i.val = x then Φ (fun j ↦ (c hx.choose * vvec hx.choose j) • w₀) else 0
    have hu_mem : ∀ x ∈ ts, u x ∈ π x := fun x hx ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      have hex : ∃ i' : I, i'.val = i.val := ⟨i, rfl⟩
      simp only [u, dite_eq_left hex, Subtype.ext hex.choose_spec]; exact hvvec_mem i (c i)
    have hu_sum : ∑ x ∈ ts, u x = 0 := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
      have hcong : ∑ i ∈ t, u i.val = ∑ i ∈ t, Φ (fun j ↦ (c i * vvec i j) • w₀) :=
        Finset.sum_congr rfl fun i _ ↦ by
          have hex : ∃ i' : I, i'.val = i.val := ⟨i, rfl⟩
          simp only [u, dite_eq_left hex, Subtype.ext hex.choose_spec]
      rw [hcong, ← map_sum]
      have hvec0 : (∑ i ∈ t, fun j ↦ (c i * vvec i j) • w₀) = 0 := funext fun j ↦ by
        rw [Finset.sum_apply, ← Finset.sum_smul]
        have hj := congr_fun hsum j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
        rw [hj, zero_smul]
        rfl
      rw [hvec0, map_zero]
    have hall := bgl_sum_eq_zero_of_pseudoArc hπ hts_card hu_mem hu_sum
    intro i hi
    have hui := hall i.val (Finset.mem_image_of_mem _ hi)
    have hex : ∃ i' : I, i'.val = i.val := ⟨i, rfl⟩
    simp only [u, dite_eq_left hex, Subtype.ext hex.choose_spec] at hui
    have hfun := Φ.injective (hui.trans (map_zero Φ).symm)
    by_contra hci; apply hvvec_ne i; ext j
    exact (mul_eq_zero.mp ((smul_eq_zero.mp (congr_fun hfun j)).resolve_right hw₀)).resolve_left hci
  let d : Fin (k - 3) → I :=
      fun m ↦ ⟨s ⟨m.val + 3, by omega⟩, fun h ↦ rstar.property (h ▸ hs_mem _)⟩
  have hd_inj : Function.Injective d := fun a b h ↦ Fin.ext (by
    have := congr_arg Fin.val (hs_inj (congr_arg (Subtype.val : I → ι) h))
    dsimp only at this; omega)
  have hd_val : ∀ m : Fin (k - 3), vvec (d m) = Pi.single ⟨m.val + 3, by omega⟩ 1 := fun m ↦ by
    have hmem : s ⟨m.val + 3, by omega⟩ ∈ S₀ := hs_mem _
    simp only [d, vvec, dite_eq_left hmem]
    have hidx : eS.symm ⟨s ⟨m.val + 3, by omega⟩, hmem⟩ =
        (⟨m.val + 3, by omega⟩ : Fin k).castSucc :=
      eS.injective (by simp [s])
    rw [hidx, Fin.lastCases_castSucc]
  have ⟨h1, h2⟩ := bgl_scalar_arc_bound hk vvec hvvec_li d hd_inj hd_val
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  rw [hcard_I] at h1 h2
  exact ⟨by omega, fun hodd ↦ by have := h2 hodd; omega⟩

end LinePseudoArcObstruction

end Projectivization
