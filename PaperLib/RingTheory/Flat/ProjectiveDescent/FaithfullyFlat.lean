module

public import PaperLib.RingTheory.Flat.ProjectiveDescent.MittagLeffler
public import Mathlib.Data.ZMod.Defs

import PaperLib.LinearAlgebra.Projective.Kaplansky
import Mathlib.SetTheory.Ordinal.FixedPointApproximants

/-!
# Faithfully Flat Descent of Projectivity (Raynaud–Gruson / Perry)

This module proves the **Raynaud–Gruson (1971) / Perry (2010) theorem on faithfully flat
descent of projectivity** under standard Lean axioms
(and Stacks Project Tag 059S):

1. **Countable back-and-forth (zig-zag) closure**: given an
   internal direct sum decomposition `S ⊗[R] M = ⨁ a: A, D a` into countably generated
   `S`-submodules and any `x₀: M`, iterating finite direct-sum supports and countable pure-tensor
   preimages produces countable subsets `C ⊆ M` (`x₀ ∈ C`) and `Δ ⊆ A` such that
   `(Submodule.span R C).baseChange S = ⨆ a ∈ Δ, D a`.
2. **Adapted-pair quotient projectivity**: for a faithfully
   flat commutative `R`-algebra `S` and adapted pairs `(N₁, J₁)` and `(N₂, J₂)` with `N₁ ≤ N₂`
   and `J₁ ⊆ J₂`, we establish an `S`-linear equivalence
   `S ⊗[R] (↥N₂ ⧸ N₁.comap N₂.subtype) ≃ₗ[S] ⨁ a: ↑(J₂ \ J₁), D a.1`, deduce that
   `↥N₂ ⧸ N₁.comap N₂.subtype` is flat and Mittag–Leffler over `R`, and when
   `N₂ = N₁ ⊔ Submodule.span R C` for a countable set `C`, invoke the Bass–Raynaud–Gruson
   countable criterion (`PaperLib.Module.projective_of_countable_span_of_flat_of_isMittagLeffler`)
   to prove projectivity of the quotient and construct a projective complement `K ≤ N₂` with
   `Disjoint N₁ K` and `N₁ ⊔ K = N₂`.
3. **Transfinite adapted dévissage and descent**: applying
   Kaplansky's decomposition theorem (`Module.Projective.exists_isInternal_countable_projective`) to
   `S ⊗[R] M`, constructing a continuous ordinal-indexed adapted filtration `(N α, J α)` up to
   `γ = (Order.succ (Cardinal.mk M)).ord`, and splitting each successor step yields an internal
   direct sum decomposition `M ≃ₗ[R] ⨁ a: γ.ToType, K α` into projective `R`-modules.
4. **Sharpness witnesses**: explicit witnesses over
   `ℤ ↪ ℚ` (flat, not faithfully flat) and `ℤ ↠ ZMod 2` (surjective, not flat) showing that
   neither flatness alone nor surjectivity alone suffices for descent of projectivity.

## Main declarations

* `PaperLib.Submodule.exists_countable_span_baseChange_eq_biSup`: countable back-and-forth closure
  for adapted submodules.
* `PaperLib.Submodule.projective_quotient_and_exists_complement_of_adapted_countable_sup`:
  projectivity and splitting of countably incrementing adapted quotients
.
* `PaperLib.Submodule.baseChange_quotient_linearEquiv_directSum`,
  `PaperLib.Submodule.projective_baseChange_quotient_of_adapted`,
  `PaperLib.Submodule.flat_and_isMittagLeffler_quotient_of_adapted`: adapted-pair quotient
  equivalence, base-changed projectivity, and flatness/Mittag–Lefferness
.
* `PaperLib.Module.Projective.of_faithfullyFlat_tensorProduct`,
  `PaperLib.Module.projective_tensorProduct_iff_of_faithfullyFlat`,
  `PaperLib.Module.Projective.of_isBaseChange_of_faithfullyFlat`,
  `PaperLib.Module.projective_iff_of_isBaseChange_of_faithfullyFlat`,
  `PaperLib.RingHom.FaithfullyFlat.projective_of_tensorProduct`,
  `PaperLib.RingHom.FaithfullyFlat.projective_tensorProduct_iff`:
  Raynaud–Gruson / Perry faithfully flat descent of projectivity
.
* `PaperLib.Module.not_faithfullyFlat_int_rat`,
  `PaperLib.Module.subsingleton_rat_tensor_int_quot_two`,
  `PaperLib.Module.projective_rat_tensor_int_quot_two`, `PaperLib.Module.ratTensorRatEquiv`,
  `PaperLib.Module.projective_rat_tensor_rat`, `PaperLib.Module.not_projective_int_quot_span_two`,
  `PaperLib.RingHom.not_flat_intCast_zmod_two`, `PaperLib.Module.zModTwoTensorIntQuotTwoEquiv`,
  `PaperLib.Module.projective_zModTwo_tensor_int_quot_two`,
  `PaperLib.Module.Projective.descent_sharpness_flat_not_faithfullyFlat`,
  `PaperLib.Module.Projective.descent_sharpness_surjective_not_flat`:
  sharpness witnesses.

## References

* Nathaniel Gallup, *Well-Ordered Flag Spaces as Functors of Points*, arXiv:2112.00327 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open TensorProduct LinearMap Submodule DirectSum

namespace PaperLib

/-! ### 1. Countable back-and-forth closure for adapted submodules -/

section AdaptedZigzag

namespace Submodule

universe u v w u_a

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  {S : Type w} [CommRing S] [Algebra R S]

/-- **Countable back-and-forth closure for adapted submodules**: given an internal direct-sum
decomposition `S ⊗[R] M = ⨁ a : A, D a` into countably generated `S`-submodules and any element
`x₀ : M`, there exist countable subsets `C : Set M` with `x₀ ∈ C` and `Δ : Set A` such that
`(Submodule.span R C).baseChange S = ⨆ a ∈ Δ, D a`. -/
theorem exists_countable_span_baseChange_eq_biSup
    {A : Type u_a} [DecidableEq A]
    (D : A → Submodule S (S ⊗[R] M)) (hD : DirectSum.IsInternal D)
    (hcnt : ∀ a : A, ∃ G : Set (D a), G.Countable ∧ Submodule.span S G = ⊤)
    (x₀ : M) :
    ∃ (C : Set M) (Δ : Set A),
      x₀ ∈ C ∧ C.Countable ∧ Δ.Countable ∧
        (Submodule.span R C).baseChange S = ⨆ a ∈ Δ, D a := by
  classical
  let e : (⨁ a : A, D a) ≃ₗ[S] (S ⊗[R] M) :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap D) hD
  let suppM (x : M) : Finset A := (e.symm ((1 : S) ⊗ₜ[R] x)).support
  have hmem_supp (x : M) : (1 : S) ⊗ₜ[R] x ∈ ⨆ a ∈ (suppM x : Set A), D a := by
    let d : ⨁ a : A, D a := e.symm ((1 : S) ⊗ₜ[R] x)
    have hd : d = ∑ a ∈ d.support, DirectSum.of (fun a ↦ D a) a (d a) :=
      (DirectSum.sum_support_of d).symm
    have hsum : (1 : S) ⊗ₜ[R] x = ∑ a ∈ d.support, (d a : S ⊗[R] M) := by
      calc
        (1 : S) ⊗ₜ[R] x = e d := (e.apply_symm_apply _).symm
        _ = ∑ a ∈ d.support, e (DirectSum.of (fun a ↦ D a) a (d a)) := by
              conv_lhs => rw [hd]
              rw [map_sum]
        _ = ∑ a ∈ d.support, (d a : S ⊗[R] M) := Finset.sum_congr rfl fun a _ ↦ by
              change DirectSum.coeLinearMap D (DirectSum.of (fun b ↦ D b) a (d a)) = _
              rw [DirectSum.coeLinearMap_of]
    rw [hsum]
    exact Submodule.sum_mem _ fun a ha ↦
      le_biSup D (show a ∈ (suppM x : Set A) from Finset.mem_coe.mpr ha) (d a).property
  let F_set (z : S ⊗[R] M) : Finset M := (TensorProduct.exists_finset z).choose.image Prod.snd
  have hmem_F (z : S ⊗[R] M) :
      z ∈ Submodule.span S (TensorProduct.mk R S M 1 '' (F_set z : Set M)) := by
    have hz : z = ∑ p ∈ (TensorProduct.exists_finset z).choose, p.1 ⊗ₜ[R] p.2 :=
      (TensorProduct.exists_finset z).choose_spec
    have hsum_mem : (∑ p ∈ (TensorProduct.exists_finset z).choose, p.1 ⊗ₜ[R] p.2) ∈
        Submodule.span S (TensorProduct.mk R S M 1 '' (F_set z : Set M)) := by
      refine Submodule.sum_mem _ fun p hp ↦ ?_
      rw [TensorProduct.tmul_eq_smul_one_tmul]
      have hp_mem : p.2 ∈ (F_set z : Set M) := by
        dsimp only [F_set]
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      exact Submodule.smul_mem _ p.1 (Submodule.subset_span ⟨p.2, hp_mem, rfl⟩)
    exact Eq.mpr
      (congrArg (· ∈ Submodule.span S (TensorProduct.mk R S M 1 '' (F_set z : Set M))) hz)
      hsum_mem
  let G (a : A) : Set (D a) := (hcnt a).choose
  have hG_cnt (a : A) : (G a).Countable := (hcnt a).choose_spec.1
  have hG_span (a : A) : Submodule.span S (G a) = ⊤ := (hcnt a).choose_spec.2
  let M_of (a : A) : Set M := ⋃ g ∈ G a, (F_set g.val : Set M)
  have hM_of_cnt (a : A) : (M_of a).Countable :=
    (hG_cnt a).biUnion fun g _ ↦ (F_set g.val).finite_toSet.countable
  have hD_le_M_of (a : A) : D a ≤ Submodule.span S (TensorProduct.mk R S M 1 '' M_of a) := by
    have hD_span : D a = Submodule.span S ((D a).subtype '' G a) := by
      rw [← Submodule.map_span, hG_span a, Submodule.map_top, Submodule.range_subtype]
    rw [hD_span, Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    exact Submodule.span_mono (Set.image_mono (Set.subset_biUnion_of_mem hg)) (hmem_F g.val)
  let Δ_of (C' : Set M) : Set A := ⋃ x ∈ C', (suppM x : Set A)
  let C_seq : ℕ → Set M := Nat.rec {x₀} fun _ C' ↦ C' ∪ ⋃ a ∈ Δ_of C', M_of a
  let Δ_seq (n : ℕ) : Set A := Δ_of (C_seq n)
  have hC_cnt : ∀ n : ℕ, (C_seq n).Countable := fun n ↦ by
    induction n with
    | zero => exact Set.countable_singleton x₀
    | succ n ih =>
      have hΔn : (Δ_seq n).Countable := ih.biUnion fun x _ ↦ (suppM x).finite_toSet.countable
      exact ih.union (hΔn.biUnion fun a _ ↦ hM_of_cnt a)
  have hΔ_cnt : ∀ n : ℕ, (Δ_seq n).Countable := fun n ↦
    (hC_cnt n).biUnion fun x _ ↦ (suppM x).finite_toSet.countable
  let C : Set M := ⋃ n : ℕ, C_seq n
  let Δ : Set A := ⋃ n : ℕ, Δ_seq n
  refine ⟨C, Δ, Set.mem_iUnion.mpr ⟨0, rfl⟩, Set.countable_iUnion hC_cnt,
    Set.countable_iUnion hΔ_cnt, ?_⟩
  rw [Submodule.baseChange_span]
  refine le_antisymm (Submodule.span_le.mpr ?_) (iSup₂_le ?_)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
    have hsub : (suppM x : Set A) ⊆ Δ :=
      (Set.subset_biUnion_of_mem (u := fun y ↦ (suppM y : Set A)) hxn).trans
        (Set.subset_iUnion Δ_seq n)
    have hle : (⨆ a ∈ (suppM x : Set A), D a) ≤ ⨆ a ∈ Δ, D a := biSup_mono hsub
    exact hle (hmem_supp x)
  · intro a ha
    obtain ⟨n, han⟩ := Set.mem_iUnion.mp ha
    have hsub : M_of a ⊆ C :=
      (Set.subset_union_right.trans' (Set.subset_biUnion_of_mem (u := M_of) han)).trans
        (Set.subset_iUnion C_seq (n + 1))
    exact (hD_le_M_of a).trans (Submodule.span_mono (Set.image_mono hsub))

end Submodule

end AdaptedZigzag

/-! ### 2. Projectivity and splitting of countably incrementing adapted quotients -/

section AdaptedQuotient

namespace Submodule

universe u v w u_a

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
  {S : Type w} [CommRing S] [Algebra R S]

/-- Internal direct-sum identification `(⨆ a ∈ s, D a) ≃ₗ[S] ⨁ a : s, D a.1` for any subset `s`
of indices in an internal direct sum `DirectSum.IsInternal D`. -/
private noncomputable def biSupLinearEquivDirectSum
    {P : Type*} [AddCommGroup P] [Module S P]
    {A : Type u_a} [DecidableEq A]
    (D : A → Submodule S P) (hD : DirectSum.IsInternal D) (s : Set A) :
    ↥(⨆ a ∈ s, D a) ≃ₗ[S] (⨁ a : s, D a.val) := by
  classical
  have hDs : DirectSum.IsInternal (fun i : s ↦ (D i.val).comap (⨆ j ∈ s, D j).subtype) :=
    DirectSum.isInternal_biSup_submodule_of_iSupIndep s
      (hD.submodule_iSupIndep.comp Subtype.val_injective)
  exact (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hDs).symm.trans
    (DirectSum.congrLinearEquiv fun i : s ↦ Submodule.submoduleOfEquivOfLe (le_biSup D i.property))

/-- **Adapted-pair quotient direct-sum isomorphism**: if `S` is flat over `R`, `S ⊗[R] M` is
decomposed as an internal direct sum `⨁ a : A, D a`, and `N₁ ≤ N₂` are `R`-submodules of `M`
adapted to `J₁ ⊆ J₂` (`N_k.baseChange S = ⨆ a ∈ J_k, D a`), then
`S ⊗[R] (↥N₂ ⧸ N₁.comap N₂.subtype)` is `S`-linearly isomorphic to `⨁ a : ↑(J₂ \ J₁), D a.1`. -/
theorem baseChange_quotient_linearEquiv_directSum
    [Module.Flat R S]
    {A : Type u_a} [DecidableEq A]
    (D : A → Submodule S (S ⊗[R] M)) (hD : DirectSum.IsInternal D)
    {N₁ N₂ : Submodule R M} (hN : N₁ ≤ N₂)
    {J₁ J₂ : Set A} (hJ : J₁ ⊆ J₂)
    (h₁ : N₁.baseChange S = ⨆ a ∈ J₁, D a)
    (h₂ : N₂.baseChange S = ⨆ a ∈ J₂, D a) :
    Nonempty ((S ⊗[R] (↥N₂ ⧸ N₁.comap N₂.subtype)) ≃ₗ[S] (⨁ a : ↑(J₂ \ J₁), D a.val)) := by
  let K : Submodule R ↥N₂ := N₁.comap N₂.subtype
  let incl : ↥N₁ →ₗ[R] ↥N₂ := Submodule.inclusion hN
  let q : ↥N₂ →ₗ[R] (↥N₂ ⧸ K) := K.mkQ
  have hexact : Function.Exact incl q := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ]
    ext ⟨x, hx⟩
    exact ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, by rintro ⟨⟨y, hy⟩, he⟩; cases he; exact hy⟩
  let qS : (S ⊗[R] ↥N₂) →ₗ[S] (S ⊗[R] (↥N₂ ⧸ K)) := q.baseChange S
  have hqS_surj : Function.Surjective qS :=
    LinearMap.lTensor_surjective S (Submodule.mkQ_surjective K)
  have hqS_ker : LinearMap.ker qS = LinearMap.range (incl.baseChange S) := by
    have hlex : Function.Exact (incl.lTensor S) (q.lTensor S) :=
      Module.Flat.lTensor_exact S hexact
    have hker_eq : LinearMap.ker (q.lTensor S) = LinearMap.range (incl.lTensor S) :=
      LinearMap.exact_iff.mp hlex
    ext z
    exact SetLike.ext_iff.mp hker_eq z
  let e_quot_S : (S ⊗[R] (↥N₂ ⧸ K)) ≃ₗ[S]
      ((S ⊗[R] ↥N₂) ⧸ LinearMap.range (incl.baseChange S)) :=
    (qS.quotKerEquivOfSurjective hqS_surj).symm.trans (Submodule.quotEquivOfEq _ _ hqS_ker)
  let e₂ : (S ⊗[R] ↥N₂) ≃ₗ[S] N₂.baseChange S := Submodule.toBaseChange.toLinearEquiv S N₂
  have hmap_eq : (LinearMap.range (incl.baseChange S)).map e₂.toLinearMap =
      (N₁.baseChange S).comap (N₂.baseChange S).subtype := by
    have hval (u : S ⊗[R] ↥N₁) :
        ((e₂ (incl.baseChange S u) : ↥(N₂.baseChange S)) : S ⊗[R] M) =
          ((N₁.toBaseChange S u : ↥(N₁.baseChange S)) : S ⊗[R] M) := by
      induction u using TensorProduct.inductionOn with
      | tmul s x => rfl
      | add x y hx hy => simp only [map_add, Submodule.coe_add] at hx hy ⊢; rw [hx, hy]
    apply le_antisymm
    · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      change (e₂ (incl.baseChange S w) : S ⊗[R] M) ∈ N₁.baseChange S
      rw [hval w]
      exact (N₁.toBaseChange S w).property
    · intro y hy
      obtain ⟨w, hw⟩ := Submodule.toBaseChange_surjective' S N₁ hy
      refine ⟨incl.baseChange S w, ⟨w, rfl⟩, Subtype.ext ((hval w).trans hw)⟩
  let e_sub : ((S ⊗[R] ↥N₂) ⧸ LinearMap.range (incl.baseChange S)) ≃ₗ[S]
      (N₂.baseChange S ⧸ (N₁.baseChange S).comap (N₂.baseChange S).subtype) :=
    Submodule.Quotient.equiv _ _ e₂ hmap_eq
  let B₁ : Submodule S (S ⊗[R] M) := ⨆ a ∈ J₁, D a
  let B₃ : Submodule S (S ⊗[R] M) := ⨆ a ∈ J₂ \ J₁, D a
  have hsup_eq : B₁ ⊔ B₃ = N₂.baseChange S := by
    calc
      B₁ ⊔ B₃ = ⨆ a ∈ J₁ ∪ (J₂ \ J₁), D a := by
            simp only [B₁, B₃, Set.mem_union, iSup_or, iSup_sup_eq]
      _ = ⨆ a ∈ J₂, D a := by rw [Set.union_sdiff_cancel hJ]
      _ = N₂.baseChange S := h₂.symm
  have hB₃_le : B₃ ≤ N₂.baseChange S := le_sup_right.trans_eq hsup_eq
  have hdisj : Disjoint B₃ B₁ :=
    hD.submodule_iSupIndep.disjoint_biSup_biSup disjoint_sdiff_self_left
  let K₂ := (N₁.baseChange S).comap (N₂.baseChange S).subtype
  let ψ : ↥B₃ →ₗ[S] (N₂.baseChange S ⧸ K₂) :=
    K₂.mkQ.comp (Submodule.inclusion hB₃_le)
  have hψ_inj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨x, hx₃⟩ hker
    have hx₁ : x ∈ B₁ := by
      change x ∈ ⨆ a ∈ J₁, D a
      rw [← h₁]
      simpa [ψ, K₂] using LinearMap.mem_ker.mp hker
    exact Subtype.ext (Submodule.disjoint_def.mp hdisj x hx₃ hx₁)
  have hψ_surj : Function.Surjective ψ := by
    intro q_elt
    obtain ⟨⟨y, hy₂⟩, rfl⟩ := Submodule.mkQ_surjective K₂ q_elt
    rw [← hsup_eq] at hy₂
    obtain ⟨b₁, hb₁, b₃, hb₃, rfl⟩ := Submodule.mem_sup.mp hy₂
    refine ⟨⟨b₃, hb₃⟩, ?_⟩
    change K₂.mkQ ⟨b₃, hB₃_le hb₃⟩ = K₂.mkQ ⟨b₁ + b₃, _⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    change b₃ - (b₁ + b₃) ∈ N₁.baseChange S
    rw [show b₃ - (b₁ + b₃) = -b₁ by abel]
    exact (N₁.baseChange S).neg_mem (h₁ ▸ hb₁)
  let e_sdiff : (N₂.baseChange S ⧸ K₂) ≃ₗ[S] ↥B₃ :=
    (LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).symm
  let e_ds : ↥B₃ ≃ₗ[S] (⨁ a : ↑(J₂ \ J₁), D a.val) :=
    biSupLinearEquivDirectSum D hD (J₂ \ J₁)
  exact ⟨e_quot_S.trans (e_sub.trans (e_sdiff.trans e_ds))⟩

/-- **Adapted-pair base-changed quotient projectivity**: under the hypotheses of
`Submodule.baseChange_quotient_linearEquiv_directSum`, if every summand `D a` is projective
over `S`, then `S ⊗[R] (↥N₂ ⧸ N₁.comap N₂.subtype)` is projective over `S`. -/
theorem projective_baseChange_quotient_of_adapted
    [Module.Flat R S]
    {A : Type u_a} [DecidableEq A]
    (D : A → Submodule S (S ⊗[R] M)) (hD : DirectSum.IsInternal D)
    (hproj : ∀ a : A, Module.Projective S (D a))
    {N₁ N₂ : Submodule R M} (hN : N₁ ≤ N₂)
    {J₁ J₂ : Set A} (hJ : J₁ ⊆ J₂)
    (h₁ : N₁.baseChange S = ⨆ a ∈ J₁, D a)
    (h₂ : N₂.baseChange S = ⨆ a ∈ J₂, D a) :
    Module.Projective S (S ⊗[R] (↥N₂ ⧸ N₁.comap N₂.subtype)) := by
  obtain ⟨e⟩ := baseChange_quotient_linearEquiv_directSum D hD hN hJ h₁ h₂
  have _ : ∀ a : ↑(J₂ \ J₁), Module.Projective S (D a.val) := fun a ↦ hproj a.val
  exact Module.Projective.of_equiv' e.symm

/-- **Adapted-pair quotient flatness and Mittag–Lefferness**: if `S` is faithfully flat over `R`
and `(N₁, J₁)`, `(N₂, J₂)` are adapted pairs with `N₁ ≤ N₂` and `J₁ ⊆ J₂` in an internal direct
sum decomposition of `S ⊗[R] M` into projective `S`-submodules, then `↥N₂ ⧸ N₁.comap N₂.subtype`
is flat and Mittag–Leffler over `R`. -/
theorem flat_and_isMittagLeffler_quotient_of_adapted
    [Module.FaithfullyFlat R S]
    {A : Type u_a} [DecidableEq A]
    (D : A → Submodule S (S ⊗[R] M)) (hD : DirectSum.IsInternal D)
    (hproj : ∀ a : A, Module.Projective S (D a))
    {N₁ N₂ : Submodule R M} (hN : N₁ ≤ N₂)
    {J₁ J₂ : Set A} (hJ : J₁ ⊆ J₂)
    (h₁ : N₁.baseChange S = ⨆ a ∈ J₁, D a)
    (h₂ : N₂.baseChange S = ⨆ a ∈ J₂, D a) :
    Module.Flat R (↥N₂ ⧸ N₁.comap N₂.subtype) ∧
      Module.IsMittagLeffler.{max u v, u} R (↥N₂ ⧸ N₁.comap N₂.subtype) := by
  have _ : Module.Projective S (S ⊗[R] (↥N₂ ⧸ N₁.comap N₂.subtype)) :=
    projective_baseChange_quotient_of_adapted D hD hproj hN hJ h₁ h₂
  exact ⟨Module.Flat.of_flat_tensorProduct R _ S,
    Module.isMittagLeffler_of_faithfullyFlat_of_projective_tensorProduct S⟩

/-- **Projectivity and splitting of countably incrementing adapted quotients**: if `S` is
faithfully flat over `R`, `(N₁, J₁)` and `(N₂, J₂)` are adapted pairs with `N₁ ≤ N₂` and
`J₁ ⊆ J₂`, and `N₂ = N₁ ⊔ Submodule.span R C` for a countable subset `C : Set M`, then
`↥N₂ ⧸ N₁.comap N₂.subtype` is projective over `R`, and there exists a projective `R`-submodule
`K ≤ N₂` such that `Disjoint N₁ K`, `N₁ ⊔ K = N₂`, and `K ≃ₗ[R] (↥N₂ ⧸ N₁.comap N₂.subtype)`. -/
theorem projective_quotient_and_exists_complement_of_adapted_countable_sup
    [Module.FaithfullyFlat R S]
    {A : Type u_a} [DecidableEq A]
    (D : A → Submodule S (S ⊗[R] M)) (hD : DirectSum.IsInternal D)
    (hproj : ∀ a : A, Module.Projective S (D a))
    {N₁ N₂ : Submodule R M} (hN : N₁ ≤ N₂)
    {J₁ J₂ : Set A} (hJ : J₁ ⊆ J₂)
    (h₁ : N₁.baseChange S = ⨆ a ∈ J₁, D a)
    (h₂ : N₂.baseChange S = ⨆ a ∈ J₂, D a)
    {C : Set M} (hC : C.Countable) (hN₂ : N₂ = N₁ ⊔ Submodule.span R C) :
    Module.Projective R (↥N₂ ⧸ N₁.comap N₂.subtype) ∧
      ∃ K : Submodule R M,
        K ≤ N₂ ∧ Disjoint N₁ K ∧ N₁ ⊔ K = N₂ ∧
          Module.Projective R K ∧
          Nonempty (K ≃ₗ[R] (↥N₂ ⧸ N₁.comap N₂.subtype)) := by
  let K_sub : Submodule R ↥N₂ := N₁.comap N₂.subtype
  let Q := ↥N₂ ⧸ K_sub
  obtain ⟨hQ_flat, hQ_ml⟩ :=
    flat_and_isMittagLeffler_quotient_of_adapted D hD hproj hN hJ h₁ h₂
  let C' : Set ↥N₂ := N₂.subtype ⁻¹' C
  have hC'_cnt : C'.Countable := hC.preimage N₂.subtype_injective
  have hC_sub_N₂ : C ⊆ (N₂ : Set M) := fun c hc ↦
    hN₂.symm ▸ Submodule.mem_sup_right (Submodule.subset_span hc)
  have hspan_C' : (Submodule.span R C').map N₂.subtype = Submodule.span R C := by
    rw [Submodule.map_span]
    congr 1
    exact Set.image_preimage_eq_of_subset (by simpa using hC_sub_N₂)
  let S_Q : Set Q := K_sub.mkQ '' C'
  have hS_Q_cnt : S_Q.Countable := hC'_cnt.image _
  have hS_Q_span : Submodule.span R S_Q = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective K_sub q
    have hx_sup : x ∈ N₁ ⊔ Submodule.span R C := hN₂ ▸ hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx_sup
    have hz_mem : z ∈ N₂ := by
      have hsub : Submodule.span R C ≤ N₂ := hN₂.symm ▸ le_sup_right
      exact hsub hz
    obtain ⟨z', hz', hz'_val⟩ := (Submodule.mem_map).mp (hspan_C'.symm ▸ hz)
    have hz'_eq : z' = ⟨z, hz_mem⟩ := Subtype.ext hz'_val
    have hsplit : (⟨y + z, hx⟩ : ↥N₂) = ⟨y, hN hy⟩ + z' := by
      apply Subtype.ext
      rw [hz'_eq]
      rfl
    rw [hsplit, map_add]
    have hy0 : K_sub.mkQ ⟨y, hN hy⟩ = 0 := (Submodule.Quotient.mk_eq_zero K_sub).mpr hy
    rw [hy0, zero_add]
    rw [show S_Q = K_sub.mkQ '' C' from rfl, ← Submodule.map_span]
    exact Submodule.mem_map_of_mem hz'
  have hQ_proj : Module.Projective R Q :=
    Module.projective_of_countable_span_of_flat_of_isMittagLeffler ⟨S_Q, hS_Q_cnt, hS_Q_span⟩
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property K_sub.mkQ LinearMap.id
    (Submodule.mkQ_surjective K_sub)
  let K₀ : Submodule R ↥N₂ := LinearMap.range σ
  let K : Submodule R M := K₀.map N₂.subtype
  have hK_le : K ≤ N₂ := Submodule.map_subtype_le N₂ K₀
  have hK_disj : Disjoint N₁ K := by
    rw [Submodule.disjoint_def]
    rintro x hx₁ ⟨y, ⟨w, rfl⟩, rfl⟩
    have hyK : σ w ∈ K_sub := hx₁
    have hw0 : w = 0 := by
      have h1 : K_sub.mkQ (σ w) = w := LinearMap.congr_fun hσ w
      rw [← h1]
      exact (Submodule.Quotient.mk_eq_zero K_sub).mpr hyK
    simp [hw0]
  have hK_sup : N₁ ⊔ K = N₂ := by
    refine le_antisymm (sup_le hN hK_le) fun x hx ↦ ?_
    let y : ↥N₂ := ⟨x, hx⟩
    have hdiff_q : K_sub.mkQ (y - σ (K_sub.mkQ y)) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply, hσ, LinearMap.id_apply, sub_self]
    have hdiff : y - σ (K_sub.mkQ y) ∈ K_sub :=
      (Submodule.Quotient.mk_eq_zero K_sub).mp hdiff_q
    have h1 : x - (σ (K_sub.mkQ y)).val ∈ N₁ := hdiff
    have h2 : (σ (K_sub.mkQ y)).val ∈ K := ⟨σ (K_sub.mkQ y), ⟨K_sub.mkQ y, rfl⟩, rfl⟩
    rw [show x = (x - (σ (K_sub.mkQ y)).val) + (σ (K_sub.mkQ y)).val by abel]
    exact Submodule.add_mem_sup h1 h2
  have hσ_inj : Function.Injective σ :=
    Function.LeftInverse.injective (LinearMap.congr_fun hσ)
  let eKQ : K ≃ₗ[R] Q :=
    ((Submodule.equivMapOfInjective N₂.subtype N₂.subtype_injective K₀).symm).trans
      (LinearEquiv.ofInjective σ hσ_inj).symm
  have hK_proj : Module.Projective R K := Module.Projective.of_equiv' eKQ.symm
  exact ⟨hQ_proj, K, hK_le, hK_disj, hK_sup, hK_proj, ⟨eKQ⟩⟩

end Submodule

end AdaptedQuotient

/-! ### 3. Transfinite adapted dévissage and faithfully flat descent of projectivity -/

section RaynaudGrusonPerry

universe u v w

/-- Linearly ordered independence criterion for submodules: if `I` is a linear order and each `D a`
is disjoint from `⨆ b : {b : I // b < a}, D b.1`, then `D` is supremum-independent (`iSupIndep D`).
-/
private theorem iSupIndep_of_disjoint_iSup_lt {R : Type u} [Ring R] {I P : Type*}
    [LinearOrder I] [AddCommGroup P] [Module R P] (D : I → Submodule R P)
    (hdisj : ∀ a : I, Disjoint (D a) (⨆ b : {b : I // b < a}, D b.val)) : iSupIndep D := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  have key : ∀ (n : ℕ) (s : Finset I), s.card = n → ∀ (v : I → P),
      (∀ i ∈ s, v i ∈ D i) → ∑ i ∈ s, v i = 0 → ∀ i ∈ s, v i = 0 := by
    intro n
    induction n with
    | zero =>
      intro s hs _ _ _ i hi
      exact (Finset.notMem_empty i (Finset.card_eq_zero.mp hs ▸ hi)).elim
    | succ n ih =>
      intro s hs v hv hsum
      have hs_ne : s.Nonempty := Finset.card_pos.mp (hs ▸ Nat.succ_pos n)
      let m := s.max' hs_ne
      have hm_mem : m ∈ s := Finset.max'_mem s hs_ne
      have hsplit : v m + ∑ j ∈ s.erase m, v j = 0 :=
        (Finset.add_sum_erase s v hm_mem).trans hsum
      have hvm_sup : v m ∈ ⨆ b : {b : I // b < m}, D b.val := by
        rw [eq_neg_of_add_eq_zero_left hsplit]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj ↦ ?_)
        have hj_mem : j ∈ s := Finset.mem_of_mem_erase hj
        have hj_lt : j < m := lt_of_le_of_ne (Finset.le_max' s j hj_mem) (Finset.ne_of_mem_erase hj)
        exact le_iSup (fun b : {b : I // b < m} ↦ D b.val) ⟨j, hj_lt⟩ (hv j hj_mem)
      have hvm_zero : v m = 0 := Submodule.disjoint_def.mp (hdisj m) (v m) (hv m hm_mem) hvm_sup
      have herase_zero := ih (s.erase m)
        (by rw [Finset.card_erase_of_mem hm_mem, hs, Nat.succ_sub_one]) v
        (fun j hj ↦ hv j (Finset.mem_of_mem_erase hj)) (by rwa [hvm_zero, zero_add] at hsplit)
      intro i hi
      by_cases him : i = m
      · exact him ▸ hvm_zero
      · exact herase_zero i (Finset.mem_erase.mpr ⟨him, hi⟩)
  exact fun s v hv hsum ↦ key s.card s rfl v hv hsum

private theorem le_iSup_toType_of_lt {P : Type*} [CompleteLattice P] (f : Ordinal.{v} → P)
    {α β : Ordinal.{v}} (hlt : α < β) :
    f α ≤ ⨆ a : β.ToType, f (Ordinal.ToType.toOrd a).val := by
  let a : β.ToType := Ordinal.ToType.mk ⟨α, hlt⟩
  have ha : (Ordinal.ToType.toOrd a).val = α := by simp [a]
  exact le_iSup_of_le a (by rw [ha])

namespace Module

/-- **Raynaud–Gruson (1971) / Perry (2010) Theorem on Faithfully Flat Descent of Projectivity**
(Stacks Project Tag 059S): if `S` is a faithfully flat commutative `R`-algebra and `S ⊗[R] M` is
projective over `S`, then `M` is projective over `R`. -/
theorem Projective.of_faithfullyFlat_tensorProduct
    (R : Type u) (M : Type v) (S : Type w)
    [CommRing R] [AddCommGroup M] [Module R M]
    [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    [Module.Projective S (S ⊗[R] M)] :
    Module.Projective R M := by
  classical
  obtain ⟨A, instDec, D, hD, hD_proj, hD_cnt⟩ :=
    Module.Projective.exists_isInternal_countable_projective (R := S) (P := S ⊗[R] M)
  let zigzag (x : M) :=
    Submodule.exists_countable_span_baseChange_eq_biSup (R := R) (S := S) D hD hD_cnt x
  let succPair (p : Submodule R M × Set A) : Submodule R M × Set A :=
    if hne : ((p.1 : Set M)ᶜ).Nonempty then
      let x := hne.choose
      (p.1 ⊔ Submodule.span R (zigzag x).choose, p.2 ∪ (zigzag x).choose_spec.choose)
    else p
  let pair : Ordinal.{v} → Submodule R M × Set A := fun o ↦
    Ordinal.limitRecOn o (⊥, ∅) (fun _ p ↦ succPair p)
      (fun o _ f ↦ (⨆ β : Set.Iio o, (f β.val β.property).1, ⋃ β : Set.Iio o,
          (f β.val β.property).2))
  let N : Ordinal.{v} → Submodule R M := fun o ↦ (pair o).1
  let J : Ordinal.{v} → Set A := fun o ↦ (pair o).2
  have hpair_zero : pair 0 = (⊥, ∅) := Ordinal.limitRecOn_zero _ _ _
  have hN_zero : N 0 = ⊥ := congrArg Prod.fst hpair_zero
  have hJ_zero : J 0 = ∅ := congrArg Prod.snd hpair_zero
  have hpair_succ (α : Ordinal.{v}) : pair (α + 1) = succPair (pair α) :=
    Ordinal.limitRecOn_add_one α _ _ _
  have hpair_limit {o : Ordinal.{v}} (ho : Order.IsSuccLimit o) :
      pair o = (⨆ β : Set.Iio o, N β.val, ⋃ β : Set.Iio o, J β.val) :=
    Ordinal.limitRecOn_limit o _ _ _ ho
  have hN_le_succ (α : Ordinal.{v}) : N α ≤ N (α + 1) := by
    change (pair (α + 1)).1 ≥ (pair α).1
    rw [hpair_succ]
    dsimp only [succPair]
    split_ifs
    · exact le_sup_left
    · exact le_rfl
  have hJ_le_succ (α : Ordinal.{v}) : J α ⊆ J (α + 1) := by
    change (pair α).2 ⊆ (pair (α + 1)).2
    rw [hpair_succ]
    dsimp only [succPair]
    split_ifs
    · exact Set.subset_union_left
    · exact Set.Subset.rfl
  have hN_mono : Monotone N := by
    intro α β hαβ
    induction β using Ordinal.limitRecOn with
    | zero => rw [nonpos_iff_eq_zero.mp hαβ]
    | add_one β ih =>
      rcases lt_or_eq_of_le hαβ with hlt | rfl
      · exact (ih (Order.le_of_lt_succ hlt)).trans (hN_le_succ β)
      · exact le_rfl
    | limit o ho _ =>
      rcases lt_or_eq_of_le hαβ with hlt | rfl
      · change N α ≤ (pair o).1
        rw [hpair_limit ho]
        exact le_iSup (fun β : Set.Iio o ↦ N β.val) ⟨α, hlt⟩
      · exact le_rfl
  have hJ_mono : Monotone J := by
    intro α β hαβ
    induction β using Ordinal.limitRecOn with
    | zero => rw [nonpos_iff_eq_zero.mp hαβ]
    | add_one β ih =>
      rcases lt_or_eq_of_le hαβ with hlt | rfl
      · exact (ih (Order.le_of_lt_succ hlt)).trans (hJ_le_succ β)
      · exact Set.Subset.rfl
    | limit o ho _ =>
      rcases lt_or_eq_of_le hαβ with hlt | rfl
      · change J α ⊆ (pair o).2
        rw [hpair_limit ho]
        exact Set.subset_iUnion (fun β : Set.Iio o ↦ J β.val) ⟨α, hlt⟩
      · exact Set.Subset.rfl
  have hadapted : ∀ α : Ordinal.{v}, (N α).baseChange S = ⨆ a ∈ J α, D a := by
    intro α
    induction α using Ordinal.limitRecOn with
    | zero =>
      rw [hN_zero, hJ_zero, Submodule.baseChange_bot]
      simp
    | add_one α ih =>
      change (pair (α + 1)).1.baseChange S = ⨆ a ∈ (pair (α + 1)).2, D a
      rw [hpair_succ]
      dsimp only [succPair]
      split_ifs with hne
      · have hspec := (zigzag hne.choose).choose_spec.choose_spec
        change (N α ⊔ Submodule.span R (zigzag hne.choose).choose).baseChange S =
          ⨆ a ∈ J α ∪ (zigzag hne.choose).choose_spec.choose, D a
        rw [Submodule.baseChange_sup, ih]
        conv_lhs => rw [hspec.2.2.2]
        simp only [Set.mem_union, iSup_or, iSup_sup_eq]
      · exact ih
    | limit o ho ih =>
      have hNo : N o = ⨆ β : Set.Iio o, N β.val := congrArg Prod.fst (hpair_limit ho)
      have hJo : J o = ⋃ β : Set.Iio o, J β.val := congrArg Prod.snd (hpair_limit ho)
      rw [hNo, hJo, Submodule.baseChange_iSup]
      refine le_antisymm ?_ ?_
      · refine iSup_le fun β ↦ ?_
        rw [ih β.val β.property]
        exact biSup_mono (Set.subset_iUnion (fun γ : Set.Iio o ↦ J γ.val) β)
      · refine iSup₂_le fun a ha ↦ ?_
        obtain ⟨β, hβa⟩ := Set.mem_iUnion.mp ha
        exact le_iSup_of_le β ((ih β.val β.property).symm ▸ le_biSup D hβa)
  have hsucc_cnt : ∀ α : Ordinal.{v},
      ∃ C : Set M, C.Countable ∧ N (α + 1) = N α ⊔ Submodule.span R C := by
    intro α
    change ∃ C : Set M, C.Countable ∧ (pair (α + 1)).1 = N α ⊔ Submodule.span R C
    rw [hpair_succ]
    dsimp only [succPair]
    split_ifs with hne
    · exact ⟨(zigzag hne.choose).choose, (zigzag hne.choose).choose_spec.choose_spec.2.1, rfl⟩
    · refine ⟨∅, Set.countable_empty, ?_⟩
      change N α = N α ⊔ Submodule.span R ∅
      simp
  let γ : Ordinal.{v} := (Order.succ (Cardinal.mk M)).ord
  have hN_top : N γ = ⊤ := by
    by_contra hne_top
    have hcompl_ne : ∀ α < γ, ((N α : Set M)ᶜ).Nonempty := fun α hα ↦ by
      rw [← Set.ne_empty_iff_nonempty, Ne, Set.compl_empty_iff]
      intro hu
      apply hne_top
      rw [eq_top_iff]
      intro m _
      exact hN_mono hα.le (by rw [← SetLike.mem_coe, hu]; exact Set.mem_univ m)
    let pick : Ordinal.{v} → M := fun α ↦
      if h : ((N α : Set M)ᶜ).Nonempty then h.choose else 0
    have hinj : Set.InjOn pick (Set.Iio γ) := by
      intro α hα β hβ hEq
      wlog hlt : α < β generalizing α β
      · rcases lt_trichotomy α β with hlt' | rfl | hgt
        · exact (hlt hlt').elim
        · rfl
        · exact (this hβ hα hEq.symm hgt).symm
      have hα_c := hcompl_ne α hα
      have hβ_c := hcompl_ne β hβ
      have hpα : pick α = hα_c.choose := dite_eq_left hα_c
      have hpβ : pick β = hβ_c.choose := dite_eq_left hβ_c
      have hmem_succ : hα_c.choose ∈ N (α + 1) := by
        change hα_c.choose ∈ (pair (α + 1)).1
        rw [hpair_succ]
        dsimp only [succPair]
        rw [dite_eq_left hα_c]
        exact Submodule.mem_sup_right
          (Submodule.subset_span (zigzag hα_c.choose).choose_spec.choose_spec.1)
      exact (hβ_c.choose_spec (hpβ ▸ hEq ▸ hpα ▸
        hN_mono (Order.succ_le_of_lt hlt) hmem_succ)).elim
    exact Cardinal.not_injective_limitation_set pick hinj
  choose C_step hC_step_cnt hN_succ_eq using hsucc_cnt
  have hstep_comp : ∀ α : Ordinal.{v}, ∃ K : Submodule R M,
      K ≤ N (α + 1) ∧ Disjoint (N α) K ∧ N α ⊔ K = N (α + 1) ∧ Module.Projective R K := by
    intro α
    obtain ⟨_, K, hK_le, hK_disj, hK_sup, hK_proj, _⟩ :=
      Submodule.projective_quotient_and_exists_complement_of_adapted_countable_sup
        D hD hD_proj (hN_le_succ α) (hJ_le_succ α) (hadapted α) (hadapted (α + 1))
        (hC_step_cnt α) (hN_succ_eq α)
    exact ⟨K, hK_le, hK_disj, hK_sup, hK_proj⟩
  choose K hK_le hK_disj hK_sup hK_proj using hstep_comp
  have hsup_eq : ∀ β : Ordinal.{v},
      (⨆ α : β.ToType, K (Ordinal.ToType.toOrd α).val) = N β := by
    intro β
    induction β using Ordinal.limitRecOn with
    | zero =>
      rw [hN_zero, iSup_eq_bot]
      intro α
      exact (IsEmpty.false α).elim
    | add_one β ih =>
      rw [← hK_sup β, ← ih]
      refine le_antisymm (iSup_le fun a ↦ ?_) (sup_le ?_ ?_)
      · let α := Ordinal.ToType.toOrd a
        have hα_lt : α.val < Order.succ β := α.property
        rcases Order.lt_succ_iff_eq_or_lt.mp hα_lt with heq | hlt
        · change K α.val ≤ _; rw [heq]; exact le_sup_right
        · exact le_sup_of_le_left (le_iSup_toType_of_lt K hlt)
      · exact iSup_le fun b ↦ le_iSup_toType_of_lt K
          (lt_trans (Set.mem_Iio.mp (Ordinal.ToType.toOrd b).property) (Order.lt_succ β))
      · exact le_iSup_toType_of_lt K (Order.lt_succ β)
    | limit o ho ih =>
      have hNo : N o = ⨆ β : Set.Iio o, N β.val := congrArg Prod.fst (hpair_limit ho)
      refine le_antisymm (iSup_le fun a ↦ ?_) ?_
      · exact (hK_le _).trans (hN_mono (ho.succ_lt (Ordinal.ToType.toOrd a).property).le)
      · rw [hNo]
        refine iSup_le fun β ↦ ?_
        rw [← ih β.val β.property]
        exact iSup_le fun a ↦ le_iSup_toType_of_lt K
          ((Set.mem_Iio.mp (Ordinal.ToType.toOrd a).property).trans (Set.mem_Iio.mp β.property))
  let K_fam : γ.ToType → Submodule R M := fun a ↦ K (Ordinal.ToType.toOrd a).val
  have hK_indep : iSupIndep K_fam := by
    refine iSupIndep_of_disjoint_iSup_lt K_fam fun a ↦ ?_
    let α := (Ordinal.ToType.toOrd a).val
    refine (hK_disj α).symm.mono_right ?_
    rw [← hsup_eq α]
    exact iSup_le fun b ↦ le_iSup_toType_of_lt K
      (Subtype.mk_lt_mk.mp (Ordinal.ToType.mk.symm.lt_iff_lt.mpr b.property))
  have hK_top : (⨆ a : γ.ToType, K_fam a) = ⊤ := (hsup_eq γ).trans hN_top
  have hK_int : DirectSum.IsInternal K_fam :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hK_indep hK_top
  have _ : ∀ a : γ.ToType, Module.Projective R (K_fam a) := fun a ↦ hK_proj _
  exact Module.Projective.of_equiv' (LinearEquiv.ofBijective (DirectSum.coeLinearMap K_fam) hK_int)

/-- **Faithfully flat descent of projectivity (equivalence)**: along a faithfully flat
commutative `R`-algebra `S`, an `R`-module `M` is projective over `R` if and only if `S ⊗[R] M`
is projective over `S`. -/
theorem projective_tensorProduct_iff_of_faithfullyFlat
    (R : Type u) (M : Type v) (S : Type w)
    [CommRing R] [AddCommGroup M] [Module R M]
    [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S] :
    Module.Projective S (S ⊗[R] M) ↔ Module.Projective R M :=
  ⟨fun _ ↦ Projective.of_faithfullyFlat_tensorProduct R M S, fun _ ↦ inferInstance⟩

/-- **Base-change descent of projectivity**: if `S` is a faithfully flat commutative `R`-algebra
and `f : M →ₗ[R] N` exhibits `N` as the base change `IsBaseChange S f` with `N` projective over
`S`, then `M` is projective over `R`. -/
theorem Projective.of_isBaseChange_of_faithfullyFlat
    {R : Type u} {M : Type v} {S : Type w} {N : Type*}
    [CommRing R] [AddCommGroup M] [Module R M]
    [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    {f : M →ₗ[R] N} (hf : IsBaseChange S f) [Module.Projective S N] :
    Module.Projective R M := by
  have _ : Module.Projective S (S ⊗[R] M) := Module.Projective.of_equiv' hf.equiv.symm
  exact Projective.of_faithfullyFlat_tensorProduct R M S

/-- If `f : M →ₗ[R] N` satisfies `IsBaseChange S f` along a faithfully flat commutative `R`-algebra
`S`, then `N` is projective over `S` if and only if `M` is projective over `R`. -/
theorem projective_iff_of_isBaseChange_of_faithfullyFlat
    {R : Type u} {M : Type v} {S : Type w} {N : Type*}
    [CommRing R] [AddCommGroup M] [Module R M]
    [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    {f : M →ₗ[R] N} (hf : IsBaseChange S f) :
    Module.Projective S N ↔ Module.Projective R M :=
  ⟨fun _ ↦ Projective.of_isBaseChange_of_faithfullyFlat hf,
    fun _ ↦ Module.Projective.of_equiv' hf.equiv⟩

end Module

namespace RingHom.FaithfullyFlat

/-- Ring-homomorphism form of faithfully flat descent of projectivity. -/
theorem projective_of_tensorProduct
    {R : Type u} [CommRing R] {S : Type w} [CommRing S] {f : R →+* S}
    (hf : f.FaithfullyFlat) {M : Type v} [AddCommGroup M] [Module R M]
    (hproj : let _ : Algebra R S := f.toAlgebra; Module.Projective S (S ⊗[R] M)) :
    Module.Projective R M := by
  algebraize [f]
  exact Module.Projective.of_faithfullyFlat_tensorProduct R M S

/-- Along a faithfully flat homomorphism `f : R →+* S` of commutative rings, `S ⊗[R] M` is
projective over `S` if and only if `M` is projective over `R`. -/
theorem projective_tensorProduct_iff
    {R : Type u} [CommRing R] {S : Type w} [CommRing S] {f : R →+* S}
    (hf : f.FaithfullyFlat) {M : Type v} [AddCommGroup M] [Module R M] :
    (let _ : Algebra R S := f.toAlgebra; Module.Projective S (S ⊗[R] M)) ↔
      Module.Projective R M := by
  algebraize [f]
  exact Module.projective_tensorProduct_iff_of_faithfullyFlat R M S

end RingHom.FaithfullyFlat

end RaynaudGrusonPerry

/-! ### 4. Sharpness witnesses for faithful flatness in projective descent -/

section SharpnessWitnesses

namespace Module

/-- The base change `ℚ ⊗[ℤ] (ℤ ⧸ Ideal.span {(2 : ℤ)})` is trivial (`Subsingleton`). -/
theorem subsingleton_rat_tensor_int_quot_two :
    Subsingleton (ℚ ⊗[ℤ] (ℤ ⧸ Ideal.span {(2 : ℤ)})) := by
  refine ⟨fun x y ↦ ?_⟩
  have hzero : ∀ z : ℚ ⊗[ℤ] (ℤ ⧸ Ideal.span {(2 : ℤ)}), z = 0 := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul q a =>
      have h2a : (2 : ℤ) • a = 0 := by
        obtain ⟨k, rfl⟩ := Ideal.Quotient.mk_surjective a
        rw [← map_zsmul, Ideal.Quotient.eq_zero_iff_mem, zsmul_eq_mul]
        exact Ideal.mem_span_singleton.mpr ⟨k, rfl⟩
      have hq : (2 : ℤ) • (q / 2) = q := by
        rw [zsmul_eq_mul]; ring
      calc
        q ⊗ₜ[ℤ] a = ((2 : ℤ) • (q / 2)) ⊗ₜ[ℤ] a := by rw [hq]
        _ = (q / 2) ⊗ₜ[ℤ] ((2 : ℤ) • a) := TensorProduct.smul_tmul (2 : ℤ) (q / 2) a
        _ = (q / 2) ⊗ₜ[ℤ] 0 := by rw [h2a]
        _ = 0 := by simp
    | add u v hu hv => rw [hu, hv, add_zero]
  rw [hzero x, hzero y]

/-- The localization map `ℤ →+* ℚ` is not faithfully flat (its base change kills the nontrivial
module `ℤ ⧸ Ideal.span {(2 : ℤ)}`). -/
theorem not_faithfullyFlat_int_rat : ¬ Module.FaithfullyFlat ℤ ℚ := by
  intro hff
  have _ : Subsingleton (ℚ ⊗[ℤ] (ℤ ⧸ Ideal.span {(2 : ℤ)})) :=
    subsingleton_rat_tensor_int_quot_two
  have hsub : Subsingleton (ℤ ⧸ Ideal.span {(2 : ℤ)}) :=
    Module.FaithfullyFlat.lTensor_reflects_triviality ℤ ℚ (ℤ ⧸ Ideal.span {(2 : ℤ)})
  have h10 : (1 : ℤ ⧸ Ideal.span {(2 : ℤ)}) = 0 := Subsingleton.elim _ _
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h10)
  omega

/-- Consequently, `ℚ ⊗[ℤ] (ℤ ⧸ Ideal.span {(2 : ℤ)})` is projective over `ℚ`. -/
theorem projective_rat_tensor_int_quot_two :
    Module.Projective ℚ (ℚ ⊗[ℤ] (ℤ ⧸ Ideal.span {(2 : ℤ)})) := by
  have _ : Subsingleton (ℚ ⊗[ℤ] (ℤ ⧸ Ideal.span {(2 : ℤ)})) :=
    subsingleton_rat_tensor_int_quot_two
  exact ⟨0, fun x ↦ Subsingleton.elim _ _⟩

/-- Explicit `ℚ`-linear equivalence `(ℚ ⊗[ℤ] ℚ) ≃ₗ[ℚ] ℚ` given by multiplication `p ⊗ q ↦ p * q`
and `r ↦ r ⊗ 1`. -/
noncomputable def ratTensorRatEquiv : (ℚ ⊗[ℤ] ℚ) ≃ₗ[ℚ] ℚ where
  toFun := TensorProduct.AlgebraTensorModule.lift
    { toFun := fun p ↦
        { toFun := fun q ↦ p * q
          map_add' := fun q₁ q₂ ↦ mul_add p q₁ q₂
          map_smul' := fun n q ↦ by simp [zsmul_eq_mul]; ring }
      map_add' := fun p₁ p₂ ↦ LinearMap.ext fun q ↦ add_mul p₁ p₂ q
      map_smul' := fun c p ↦ LinearMap.ext fun q ↦ by simp [smul_eq_mul]; ring }
  map_add' := map_add _
  map_smul' := map_smul _
  invFun r := r ⊗ₜ[ℤ] (1 : ℚ)
  left_inv x := by
    induction x using TensorProduct.inductionOn with
    | tmul p q =>
      rw [TensorProduct.AlgebraTensorModule.lift_tmul]
      change (p * q) ⊗ₜ[ℤ] (1 : ℚ) = p ⊗ₜ[ℤ] q
      have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      have h1 : p * q = (q.num : ℤ) • (p / (q.den : ℚ)) := by
        rw [zsmul_eq_mul]
        conv_lhs => rw [hq_eq]
        ring
      have hnum : (q.num : ℤ) • (1 : ℚ) = (q.den : ℤ) • q := by
        simp only [zsmul_eq_mul, Int.cast_natCast, mul_one, mul_comm (q.den : ℚ) q,
          Rat.mul_den_eq_num]
      rw [h1, TensorProduct.smul_tmul, hnum, ← TensorProduct.smul_tmul, zsmul_eq_mul,
        Int.cast_natCast, mul_div_cancel₀ _ hden]
    | add u v hu hv =>
      simp only [map_add, TensorProduct.add_tmul] at hu hv ⊢
      rw [hu, hv]
  right_inv r := by
    rw [TensorProduct.AlgebraTensorModule.lift_tmul]
    change r * 1 = r
    exact mul_one r

@[simp]
theorem ratTensorRatEquiv_tmul (p q : ℚ) :
    ratTensorRatEquiv (p ⊗ₜ[ℤ] q) = p * q := by
  change TensorProduct.AlgebraTensorModule.lift _ (p ⊗ₜ[ℤ] q) = p * q
  rw [TensorProduct.AlgebraTensorModule.lift_tmul]
  rfl

@[simp]
theorem ratTensorRatEquiv_symm_apply (r : ℚ) :
    ratTensorRatEquiv.symm r = r ⊗ₜ[ℤ] (1 : ℚ) := by
  rfl

/-- `ℚ ⊗[ℤ] ℚ` is projective over `ℚ`. -/
theorem projective_rat_tensor_rat : Module.Projective ℚ (ℚ ⊗[ℤ] ℚ) :=
  Module.Projective.of_equiv' ratTensorRatEquiv.symm

/-- The `2`-torsion module `ℤ ⧸ Ideal.span {(2 : ℤ)}` is not projective over `ℤ`. -/
theorem not_projective_int_quot_span_two :
    ¬ Module.Projective ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) := by
  intro hproj
  have _ : Module.Flat ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) := inferInstance
  exact Module.not_flat_int_quot_two inferInstance

/-- Explicit `ZMod 2`-linear equivalence
`(ZMod 2 ⊗[ℤ] (ℤ ⧸ Ideal.span {(2 : ℤ)})) ≃ₗ[ZMod 2] ZMod 2`. -/
noncomputable def zModTwoTensorIntQuotTwoEquiv :
    (ZMod 2 ⊗[ℤ] (ℤ ⧸ Ideal.span {(2 : ℤ)})) ≃ₗ[ZMod 2] ZMod 2 where
  toFun := TensorProduct.AlgebraTensorModule.lift
    { toFun := fun a ↦ a • ((Ideal.span {(2 : ℤ)}).liftQ (Algebra.linearMap ℤ (ZMod 2))
        fun k hk ↦ by
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hk
          rw [LinearMap.mem_ker, Algebra.linearMap_apply]
          change ((2 * c : ℤ) : ZMod 2) = 0
          rw [Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 from by decide, zero_mul])
      map_add' := fun a₁ a₂ ↦ add_smul a₁ a₂ _
      map_smul' := fun c a ↦ mul_smul c a _ }
  map_add' := map_add _
  map_smul' := map_smul _
  invFun c := c ⊗ₜ[ℤ] Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) 1
  left_inv x := by
    induction x using TensorProduct.inductionOn with
    | tmul a y =>
      obtain ⟨k, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [TensorProduct.AlgebraTensorModule.lift_tmul]
      change (a * ((k : ℤ) : ZMod 2)) ⊗ₜ[ℤ] Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) 1 =
        a ⊗ₜ[ℤ] Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) k
      have hk : Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) k =
          k • Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) 1 := by
        calc
          Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) k
              = (Ideal.span {(2 : ℤ)}).mkQ (k • (1 : ℤ)) := by simp
          _ = k • Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) 1 := map_zsmul _ k 1
      rw [hk, ← TensorProduct.smul_tmul, zsmul_eq_mul, mul_comm a (k : ZMod 2)]
    | add u v hu hv =>
      simp only [map_add, TensorProduct.add_tmul] at hu hv ⊢
      rw [hu, hv]
  right_inv c := by
    rw [TensorProduct.AlgebraTensorModule.lift_tmul]
    change c * ((1 : ℤ) : ZMod 2) = c
    simp

@[simp]
theorem zModTwoTensorIntQuotTwoEquiv_tmul (a : ZMod 2) (k : ℤ) :
    zModTwoTensorIntQuotTwoEquiv (a ⊗ₜ[ℤ] (k : ℤ ⧸ Ideal.span {(2 : ℤ)})) =
      a * (k : ZMod 2) := by
  change TensorProduct.AlgebraTensorModule.lift _
      (a ⊗ₜ[ℤ] Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) k) = a * (k : ZMod 2)
  rw [TensorProduct.AlgebraTensorModule.lift_tmul]
  rfl

@[simp]
theorem zModTwoTensorIntQuotTwoEquiv_symm_apply (c : ZMod 2) :
    zModTwoTensorIntQuotTwoEquiv.symm c =
      c ⊗ₜ[ℤ] Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) 1 := by
  rfl

/-- `ZMod 2 ⊗[ℤ] (ℤ ⧸ Ideal.span {(2 : ℤ)})` is projective over `ZMod 2`. -/
theorem projective_zModTwo_tensor_int_quot_two :
    Module.Projective (ZMod 2) (ZMod 2 ⊗[ℤ] (ℤ ⧸ Ideal.span {(2 : ℤ)})) :=
  Module.Projective.of_equiv' zModTwoTensorIntQuotTwoEquiv.symm

end Module

/-- The quotient ring homomorphism `Int.castRingHom (ZMod 2) : ℤ →+* ZMod 2` is not flat. -/
theorem RingHom.not_flat_intCast_zmod_two : ¬ (Int.castRingHom (ZMod 2)).Flat := by
  intro hflat
  have hflatMod : Module.Flat ℤ (ZMod 2) := by
    change (algebraMap ℤ (ZMod 2)).Flat at hflat
    exact (RingHom.flat_algebraMap_iff (R := ℤ) (S := ZMod 2)).mp hflat
  let μ : ℤ →ₗ[ℤ] ℤ := LinearMap.mulLeft ℤ 2
  have hμ : Function.Injective μ := mul_right_injective₀ (by decide : (2 : ℤ) ≠ 0)
  have hinj : Function.Injective (μ.lTensor (ZMod 2)) :=
    Module.Flat.lTensor_preserves_injective_linearMap μ hμ
  have hzero : μ.lTensor (ZMod 2) ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)) = 0 := by
    calc
      μ.lTensor (ZMod 2) ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ))
          = (1 : ZMod 2) ⊗ₜ[ℤ] ((2 : ℤ) • (1 : ℤ)) := rfl
      _ = ((2 : ℤ) • (1 : ZMod 2)) ⊗ₜ[ℤ] (1 : ℤ) :=
            (TensorProduct.smul_tmul (2 : ℤ) (1 : ZMod 2) (1 : ℤ)).symm
      _ = 0 := by
            have h20 : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
            rw [h20, TensorProduct.zero_tmul]
  have htmul0 : (1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ) = 0 := hinj (hzero.trans (map_zero _).symm)
  have h10 : (1 : ZMod 2) = 0 := by
    simpa using congrArg (TensorProduct.rid ℤ (ZMod 2)) htmul0
  exact (by decide : (1 : ZMod 2) ≠ 0) h10

namespace Module.Projective

/-- **Sharpness witness (flat, not faithfully flat)**: `ℤ ↪ ℚ` is flat yet not faithfully flat,
and both `ℤ ⧸ Ideal.span {(2 : ℤ)}` and `ℚ` have projective base change over `ℚ` while neither is
projective over `ℤ`. -/
theorem descent_sharpness_flat_not_faithfullyFlat :
    Module.Flat ℤ ℚ ∧ ¬ Module.FaithfullyFlat ℤ ℚ ∧
      Module.Projective ℚ (ℚ ⊗[ℤ] (ℤ ⧸ Ideal.span {(2 : ℤ)})) ∧
      Module.Projective ℚ (ℚ ⊗[ℤ] ℚ) ∧
      ¬ Module.Projective ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) ∧
      ¬ Module.Projective ℤ ℚ :=
  ⟨Module.flat_int_rat, Module.not_faithfullyFlat_int_rat,
    Module.projective_rat_tensor_int_quot_two, Module.projective_rat_tensor_rat,
    Module.not_projective_int_quot_span_two, Rat.not_projective_int⟩

/-- **Sharpness witness (surjective, not flat)**: `Int.castRingHom (ZMod 2) : ℤ →+* ZMod 2` is
surjective yet not flat, and `ZMod 2 ⊗[ℤ] (ℤ ⧸ Ideal.span {(2 : ℤ)})` is projective over `ZMod 2`
while `ℤ ⧸ Ideal.span {(2 : ℤ)}` is not projective over `ℤ`. -/
theorem descent_sharpness_surjective_not_flat :
    Function.Surjective (Int.castRingHom (ZMod 2)) ∧
      ¬ (Int.castRingHom (ZMod 2)).Flat ∧
      Module.Projective (ZMod 2) (ZMod 2 ⊗[ℤ] (ℤ ⧸ Ideal.span {(2 : ℤ)})) ∧
      ¬ Module.Projective ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) :=
  ⟨ZMod.intCast_surjective, RingHom.not_flat_intCast_zmod_two,
    Module.projective_zModTwo_tensor_int_quot_two, Module.not_projective_int_quot_span_two⟩

end Module.Projective

end SharpnessWitnesses

end PaperLib

end
