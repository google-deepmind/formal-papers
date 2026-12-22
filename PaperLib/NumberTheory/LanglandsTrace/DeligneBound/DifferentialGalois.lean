module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.PVAlgRep

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Differential Galois Semisimplicity of Tensor Products and Duals

This file proves Chevalley's theorem for differential modules over a differential field `(L, D)`
with algebraically closed constant field `K` of characteristic zero: finite-dimensional semisimple
differential modules are closed under products, differential submodules, tensor products, and
duals.

## Main results

1. `Dwork.isDiffSemisimple_prod`: products of semisimple differential modules are semisimple.
2. `Dwork.isDiffSemisimple_restrict`: differential submodules of semisimple differential modules
   are semisimple.
3. `Dwork.isDiffSemisimple_tensorProduct`: tensor products of finite-dimensional semisimple
   differential modules are semisimple.
4. `Dwork.isDiffSemisimple_dual`: duals of finite-dimensional semisimple differential modules are
   semisimple.
-/

public section

open scoped TensorProduct

namespace Dwork

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private lemma exists_linMap_one_eq_one' {A : Type*} [Ring A] [Nontrivial A] [Algebra K A] :
    ∃ φ : A →ₗ[K] K, φ 1 = 1 := by
  classical
  let b := Module.Basis.ofVectorSpace K A
  have hne : b.repr (1 : A) ≠ 0 := fun h0 =>
    one_ne_zero (b.repr.injective (h0.trans (map_zero b.repr).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
  exact ⟨(b.repr 1 i)⁻¹ • b.coord i, by simp [inv_mul_cancel₀ hi]⟩

private lemma isDiffSemisimple_iff_compl {D : Derivation K L L}
    {M : Type*} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M) :
    IsDiffSemisimple dM ↔ ∀ N : DiffSubmodule dM, ∃ Q : DiffSubmodule dM,
      IsCompl N.toSubmodule Q.toSubmodule := by
  constructor
  · intro h N
    obtain ⟨Q, hinf, hsup⟩ := h N
    exact ⟨Q, (DiffSubmodule.isCompl_iff_toSubmodule N Q).mp
      ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩⟩
  · intro h N
    obtain ⟨Q, hc⟩ := h N
    have hNQ := (DiffSubmodule.isCompl_iff_toSubmodule N Q).mpr hc
    exact ⟨Q, disjoint_iff.mp hNQ.disjoint, codisjoint_iff.mp hNQ.codisjoint⟩

/-- The product of two semisimple differential modules is semisimple. -/
theorem isDiffSemisimple_prod {D : Derivation K L L}
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module L M₁] [AddCommGroup M₂] [Module L M₂]
    {dM₁ : DiffMod K L D M₁} {dM₂ : DiffMod K L D M₂}
    (h₁ : IsDiffSemisimple dM₁) (h₂ : IsDiffSemisimple dM₂) :
    IsDiffSemisimple (dM₁.prod dM₂) := by
  rw [isDiffSemisimple_iff_compl] at h₁ h₂ ⊢
  intro N
  let N₁ : DiffSubmodule dM₁ :=
    { toSubmodule := N.toSubmodule.comap (LinearMap.inl L M₁ M₂)
      nabla_mem' := fun {m₁} hm₁ => by
        have h := N.nabla_mem hm₁
        change (dM₁.nabla m₁, dM₂.nabla 0) ∈ N at h
        rwa [map_zero] at h }
  let P₂ : DiffSubmodule dM₂ :=
    { toSubmodule := N.toSubmodule.map (LinearMap.snd L M₁ M₂)
      nabla_mem' := fun {m₂} hm₂ => by
        rcases hm₂ with ⟨⟨m₁, m₂'⟩, hm, rfl⟩
        exact ⟨(dM₁.nabla m₁, dM₂.nabla m₂'), N.nabla_mem hm, rfl⟩ }
  obtain ⟨C₁, hC₁⟩ := h₁ N₁
  obtain ⟨C₂, hC₂⟩ := h₂ P₂
  let Q : DiffSubmodule (dM₁.prod dM₂) :=
    { toSubmodule := C₁.toSubmodule.prod C₂.toSubmodule
      nabla_mem' := fun {x} hx => ⟨C₁.nabla_mem hx.1, C₂.nabla_mem hx.2⟩ }
  refine ⟨Q, isCompl_iff.mpr ⟨disjoint_iff.mpr (eq_bot_iff.mpr ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩⟩
  · rintro ⟨x₁, x₂⟩ ⟨hxN, hxQ⟩
    have hx₂P : x₂ ∈ P₂.toSubmodule := ⟨(x₁, x₂), hxN, rfl⟩
    have hx₂0 : x₂ = 0 := by
      have hm : x₂ ∈ (⊥ : Submodule L M₂) := (disjoint_iff.mp hC₂.disjoint).le ⟨hx₂P, hxQ.2⟩
      rwa [Submodule.mem_bot] at hm
    subst hx₂0
    have hx₁0 : x₁ = 0 := by
      have hm : x₁ ∈ (⊥ : Submodule L M₁) := (disjoint_iff.mp hC₁.disjoint).le ⟨hxN, hxQ.1⟩
      rwa [Submodule.mem_bot] at hm
    subst hx₁0
    exact Submodule.zero_mem _
  · rintro ⟨m₁, m₂⟩ _
    have hm₂ : m₂ ∈ P₂.toSubmodule ⊔ C₂.toSubmodule := hC₂.codisjoint.eq_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hm₂ with ⟨p₂, hp₂, c₂, hc₂, hm₂_eq⟩
    rcases hp₂ with ⟨⟨x₁, p₂'⟩, hxN, hp₂_eq⟩
    have hm₁ : m₁ - x₁ ∈ N₁.toSubmodule ⊔ C₁.toSubmodule :=
      hC₁.codisjoint.eq_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hm₁ with ⟨n₁, hn₁, c₁, hc₁, hsub⟩
    have heq : (m₁, m₂) = ((x₁, p₂') + (n₁, 0)) + (c₁, c₂) := by
      ext
      · change m₁ = x₁ + n₁ + c₁
        calc m₁ = x₁ + (m₁ - x₁) := (add_sub_cancel x₁ m₁).symm
          _ = x₁ + (n₁ + c₁) := by rw [← hsub]
          _ = x₁ + n₁ + c₁ := (add_assoc _ _ _).symm
      · change m₂ = p₂' + 0 + c₂
        change p₂' = p₂ at hp₂_eq
        rw [add_zero, hp₂_eq]; exact hm₂_eq.symm
    rw [heq]
    exact Submodule.add_mem_sup (N.toSubmodule.add_mem hxN hn₁) ⟨hc₁, hc₂⟩

/-- Every differential submodule of a semisimple differential module is semisimple. -/
theorem isDiffSemisimple_restrict {D : Derivation K L L}
    {M : Type*} [AddCommGroup M] [Module L M] {dM : DiffMod K L D M}
    (hM : IsDiffSemisimple dM) (N : DiffSubmodule dM) :
    IsDiffSemisimple N.restrict := by
  rw [isDiffSemisimple_iff_compl] at hM ⊢
  intro P
  let P' : DiffSubmodule dM :=
    { toSubmodule := P.toSubmodule.map N.toSubmodule.subtype
      nabla_mem' := fun {m} hm => by
        rcases hm with ⟨x, hx, rfl⟩
        exact ⟨N.restrict.nabla x, P.nabla_mem hx, rfl⟩ }
  obtain ⟨Q', hcompl⟩ := hM P'
  let Q : DiffSubmodule N.restrict :=
    { toSubmodule := Q'.toSubmodule.comap N.toSubmodule.subtype
      nabla_mem' := fun {x} hx => Q'.nabla_mem hx }
  refine ⟨Q, isCompl_iff.mpr ⟨disjoint_iff.mpr (eq_bot_iff.mpr ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩⟩
  · rintro x ⟨hxP, hxQ⟩
    have hm : x.val ∈ (⊥ : Submodule L M) :=
      (disjoint_iff.mp hcompl.disjoint).le ⟨⟨x, hxP, rfl⟩, hxQ⟩
    rw [Submodule.mem_bot] at hm ⊢
    exact Subtype.ext hm
  · intro x _
    have hmem : x.val ∈ P'.toSubmodule ⊔ Q'.toSubmodule :=
      hcompl.codisjoint.eq_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hmem with ⟨_, ⟨p, hp, rfl⟩, q, hq, hpq⟩
    have hqN : q ∈ N.toSubmodule := by
      have : q = x.val - p.val := eq_sub_of_add_eq' hpq
      rw [this]; exact N.toSubmodule.sub_mem x.property p.property
    have hx_eq : x = p + ⟨q, hqN⟩ := Subtype.ext hpq.symm
    rw [hx_eq]
    exact Submodule.add_mem_sup hp hq

private lemma isDiffSemisimple_of_diffEquiv {D : Derivation K L L}
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module L M₁] [AddCommGroup M₂] [Module L M₂]
    {dM₁ : DiffMod K L D M₁} {dM₂ : DiffMod K L D M₂}
    (e : M₁ ≃ₗ[L] M₂) (he : ∀ m : M₁, e (dM₁.nabla m) = dM₂.nabla (e m))
    (h₁ : IsDiffSemisimple dM₁) : IsDiffSemisimple dM₂ := by
  rw [isDiffSemisimple_iff_compl] at h₁ ⊢
  intro N
  let N₁ : DiffSubmodule dM₁ :=
    { toSubmodule := N.toSubmodule.comap e.toLinearMap
      nabla_mem' := fun {m} hm => by
        change e (dM₁.nabla m) ∈ N.toSubmodule
        rw [he m]; exact N.nabla_mem hm }
  obtain ⟨Q₁, hcompl⟩ := h₁ N₁
  let Q : DiffSubmodule dM₂ :=
    { toSubmodule := Q₁.toSubmodule.map e.toLinearMap
      nabla_mem' := fun {m} hm => by
        rcases hm with ⟨x, hx, rfl⟩
        exact ⟨dM₁.nabla x, Q₁.nabla_mem hx, he x⟩ }
  refine ⟨Q, isCompl_iff.mpr ⟨disjoint_iff.mpr (eq_bot_iff.mpr ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩⟩
  · rintro y ⟨hyN, ⟨x, hxQ, rfl⟩⟩
    have hx0 : x = 0 := by
      have hm : x ∈ (⊥ : Submodule L M₁) := (disjoint_iff.mp hcompl.disjoint).le ⟨hyN, hxQ⟩
      rwa [Submodule.mem_bot] at hm
    rw [Submodule.mem_bot, hx0, map_zero]
  · intro y _
    have hm : e.symm y ∈ N₁.toSubmodule ⊔ Q₁.toSubmodule :=
      hcompl.codisjoint.eq_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hm with ⟨a, ha, b, hb, hab⟩
    have hy : y = e a + e b := by
      have := congrArg e hab
      simpa using this.symm
    rw [hy]
    exact Submodule.add_mem_sup ha ⟨b, hb, rfl⟩

private lemma isGroupRepSemisimple_of_equiv {G V W : Type*} [Group G]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {ρV : G →* (V ≃ₗ[K] V)} {ρW : G →* (W ≃ₗ[K] W)}
    (e : V ≃ₗ[K] W) (he : ∀ g v, e (ρV g v) = ρW g (e v))
    (hV : IsGroupRepSemisimple ρV) : IsGroupRepSemisimple ρW := by
  intro U hU
  let U₁ : Submodule K V := U.comap e.toLinearMap
  have hU₁ : IsGroupInv ρV U₁ := fun g v hv => by
    change e (ρV g v) ∈ U; rw [he g v]; exact hU g (e v) hv
  obtain ⟨U₁', hU₁', hc⟩ := hV U₁ hU₁
  refine ⟨U₁'.map e.toLinearMap, fun g _ ⟨v, hv, hv_eq⟩ =>
    ⟨ρV g v, hU₁' g v hv, by rw [← hv_eq]; exact he g v⟩, ?_⟩
  refine isCompl_iff.mpr ⟨disjoint_iff.mpr (eq_bot_iff.mpr ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  · rintro y ⟨hyU, ⟨x, hx, rfl⟩⟩
    have hx0 : x = 0 := by
      have hm : x ∈ (⊥ : Submodule K V) := (disjoint_iff.mp hc.disjoint).le ⟨hyU, hx⟩
      rwa [Submodule.mem_bot] at hm
    rw [Submodule.mem_bot, hx0, map_zero]
  · intro y _
    have hm : e.symm y ∈ U₁ ⊔ U₁' := hc.codisjoint.eq_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hm with ⟨a, ha, b, hb, hab⟩
    have hy : y = e a + e b := by
      have := congrArg e hab
      simpa using this.symm
    rw [hy]
    exact Submodule.add_mem_sup ha ⟨b, hb, rfl⟩

private lemma isGroupRepSemisimple_of_mulEquiv {G₁ G₂ V : Type*} [Group G₁] [Group G₂]
    [AddCommGroup V] [Module K V] (e : G₁ ≃* G₂) {ρ : G₂ →* (V ≃ₗ[K] V)} :
    IsGroupRepSemisimple (ρ.comp e.toMonoidHom) ↔ IsGroupRepSemisimple ρ := by
  constructor
  · intro h U hU
    obtain ⟨U', hU', hc⟩ := h U fun g v hv => hU (e g) v hv
    exact ⟨U', fun g v hv => by simpa using hU' (e.symm g) v hv, hc⟩
  · intro h U hU
    obtain ⟨U', hU', hc⟩ := h U fun g v hv => by simpa using hU (e.symm g) v hv
    exact ⟨U', fun g v hv => hU' (e g) v hv, hc⟩

private lemma bijective_of_lTensor_bijective {E V W : Type*} [CommRing E] [Nontrivial E]
    [Algebra K E] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (hbij : Function.Bijective (LinearMap.lTensor E f)) :
    Function.Bijective f := by
  obtain ⟨φ, hφ1⟩ := exists_linMap_one_eq_one' (K := K) (A := E)
  let retV : E ⊗[K] V →ₗ[K] V := (TensorProduct.lid K V).toLinearMap.comp (LinearMap.rTensor V φ)
  let retW : E ⊗[K] W →ₗ[K] W := (TensorProduct.lid K W).toLinearMap.comp (LinearMap.rTensor W φ)
  have hcomm : ∀ u : E ⊗[K] V, f (retV u) = retW (LinearMap.lTensor E f u) := fun u => by
    induction u using TensorProduct.inductionOn with
    | tmul e v => simp only [retV, retW, LinearMap.comp_apply, LinearMap.rTensor_tmul,
        LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, LinearMap.lTensor_tmul, map_smul]
    | add x y hx hy => simp only [map_add, hx, hy]
  constructor
  · intro v₁ v₂ h12
    have h1 : LinearMap.lTensor E f ((1 : E) ⊗ₜ[K] v₁) =
        LinearMap.lTensor E f ((1 : E) ⊗ₜ[K] v₂) := by
      simp only [LinearMap.lTensor_tmul, h12]
    have h2 := congrArg retV (hbij.1 h1)
    simpa [retV, hφ1] using h2
  · intro w
    obtain ⟨u, hu⟩ := hbij.2 ((1 : E) ⊗ₜ[K] w)
    refine ⟨retV u, ?_⟩
    rw [hcomm u, hu]
    simp [retW, hφ1]

private lemma pvMerge_nabla [CharZero K] {n : ℕ}
    (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module L M₁] [AddCommGroup M₂] [Module L M₂]
    (dM₁ : DiffMod K L D M₁) (dM₂ : DiffMod K L D M₂)
    (z₁ : PVFrac D A ⊗[L] M₁) (z₂ : PVFrac D A ⊗[L] M₂) :
    pvExtNabla D A (dM₁.tensorProduct dM₂)
        ((TensorProduct.AlgebraTensorModule.distribBaseChange L (PVFrac D A) M₁ M₂).symm
          (z₁ ⊗ₜ[PVFrac D A] z₂)) =
      (TensorProduct.AlgebraTensorModule.distribBaseChange L (PVFrac D A) M₁ M₂).symm
        (pvExtNabla D A dM₁ z₁ ⊗ₜ[PVFrac D A] z₂) +
      (TensorProduct.AlgebraTensorModule.distribBaseChange L (PVFrac D A) M₁ M₂).symm
        (z₁ ⊗ₜ[PVFrac D A] pvExtNabla D A dM₂ z₂) := by
  induction z₁ using TensorProduct.inductionOn with
  | tmul f₁ m₁ =>
    induction z₂ using TensorProduct.inductionOn with
    | tmul f₂ m₂ =>
      rw [TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul, pvExtNabla_tmul,
        pvExtNabla_tmul, pvExtNabla_tmul, (pvFracDeriv D A).leibniz,
        DiffMod.tensorProduct_nabla_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add,
        TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, map_add,
        TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul,
        TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul,
        TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul,
        TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul,
        smul_eq_mul, smul_eq_mul, mul_comm f₂]
      abel
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]; abel
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]; abel

private lemma pvMerge_smul_left {n : ℕ}
    (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module L M₁] [AddCommGroup M₂] [Module L M₂]
    (c : K) (x : PVFrac D A ⊗[L] M₁) (y : PVFrac D A ⊗[L] M₂) :
    (TensorProduct.AlgebraTensorModule.distribBaseChange L (PVFrac D A) M₁ M₂).symm
        ((c • x) ⊗ₜ[PVFrac D A] y) =
      c • (TensorProduct.AlgebraTensorModule.distribBaseChange L (PVFrac D A) M₁ M₂).symm
        (x ⊗ₜ[PVFrac D A] y) := by
  have h1 : c • x = algebraMap K (PVFrac D A) c • x := (algebraMap_smul (PVFrac D A) c x).symm
  rw [h1, ← TensorProduct.smul_tmul', map_smul, algebraMap_smul]

private lemma pvMerge_smul_right {n : ℕ}
    (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module L M₁] [AddCommGroup M₂] [Module L M₂]
    (c : K) (x : PVFrac D A ⊗[L] M₁) (y : PVFrac D A ⊗[L] M₂) :
    (TensorProduct.AlgebraTensorModule.distribBaseChange L (PVFrac D A) M₁ M₂).symm
        (x ⊗ₜ[PVFrac D A] (c • y)) =
      c • (TensorProduct.AlgebraTensorModule.distribBaseChange L (PVFrac D A) M₁ M₂).symm
        (x ⊗ₜ[PVFrac D A] y) := by
  have h1 : c • y = algebraMap K (PVFrac D A) c • y := (algebraMap_smul (PVFrac D A) c y).symm
  rw [h1, TensorProduct.tmul_smul, map_smul, algebraMap_smul]

private noncomputable def pvSolTensorMap [CharZero K] {n : ℕ}
    (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module L M₁] [AddCommGroup M₂] [Module L M₂]
    (dM₁ : DiffMod K L D M₁) (dM₂ : DiffMod K L D M₂) :
    pvSolSpace D A dM₁ ⊗[K] pvSolSpace D A dM₂ →ₗ[K]
      pvSolSpace D A (dM₁.tensorProduct dM₂) :=
  let E := PVFrac D A
  let eMerge := (TensorProduct.AlgebraTensorModule.distribBaseChange L E M₁ M₂).symm
  TensorProduct.lift
    (LinearMap.mk₂ K
      (fun (v₁ : pvSolSpace D A dM₁) (v₂ : pvSolSpace D A dM₂) =>
        ⟨eMerge (v₁.val ⊗ₜ[E] v₂.val), by
          rw [mem_pvSolSpace, pvMerge_nabla, (mem_pvSolSpace D A dM₁).mp v₁.property,
            (mem_pvSolSpace D A dM₂).mp v₂.property, TensorProduct.zero_tmul,
                TensorProduct.tmul_zero,
            map_zero, add_zero]⟩)
      (fun v₁ v₁' v₂ => Subtype.ext (by
        change eMerge ((v₁.val + v₁'.val) ⊗ₜ[E] v₂.val) =
          eMerge (v₁.val ⊗ₜ[E] v₂.val) + eMerge (v₁'.val ⊗ₜ[E] v₂.val)
        rw [TensorProduct.add_tmul, map_add]))
      (fun c v₁ v₂ => Subtype.ext (pvMerge_smul_left D A c v₁.val v₂.val))
      (fun v₁ v₂ v₂' => Subtype.ext (by
        change eMerge (v₁.val ⊗ₜ[E] (v₂.val + v₂'.val)) =
          eMerge (v₁.val ⊗ₜ[E] v₂.val) + eMerge (v₁.val ⊗ₜ[E] v₂'.val)
        rw [TensorProduct.tmul_add, map_add]))
      (fun c v₁ v₂ => Subtype.ext (pvMerge_smul_right D A c v₁.val v₂.val)))

private lemma pvSolTensorMap_tmul [CharZero K] {n : ℕ}
    (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module L M₁] [AddCommGroup M₂] [Module L M₂]
    (dM₁ : DiffMod K L D M₁) (dM₂ : DiffMod K L D M₂)
    (v₁ : pvSolSpace D A dM₁) (v₂ : pvSolSpace D A dM₂) :
    (pvSolTensorMap D A dM₁ dM₂ (v₁ ⊗ₜ[K] v₂)).val =
      (TensorProduct.AlgebraTensorModule.distribBaseChange L (PVFrac D A) M₁ M₂).symm
        (v₁.val ⊗ₜ[PVFrac D A] v₂.val) := rfl

private lemma pvSolSpace_finite [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] [Module.Finite L M]
    (dM : DiffMod K L D M) (hsplit : IsSplitByPV D A dM) :
    Module.Finite K (pvSolSpace D A dM) := by
  classical
  let E := PVFrac D A
  let bM := Module.Basis.ofVectorSpace L M
  have : Finite (Module.Basis.ofVectorSpaceIndex L M) := Module.Finite.finite_basis bM
  have : Module.Finite E (E ⊗[L] M) := Module.Finite.of_basis (bM.baseChange E)
  have : Module.Finite E (E ⊗[K] pvSolSpace D A dM) :=
    Module.Finite.equiv (pvSolEvalLinearEquiv D hconst A dM hsplit).symm
  let bV := Module.Basis.ofVectorSpace K (pvSolSpace D A dM)
  have : Finite (Module.Basis.ofVectorSpaceIndex K (pvSolSpace D A dM)) :=
    Module.Finite.finite_basis (bV.baseChange E)
  exact Module.Finite.of_basis bV

private lemma pvSolSpace_finrank [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] [Module.Finite L M]
    (dM : DiffMod K L D M) (hsplit : IsSplitByPV D A dM) :
    Module.finrank K (pvSolSpace D A dM) = Module.finrank L M := by
  classical
  let E := PVFrac D A
  have : Module.Finite K (pvSolSpace D A dM) := pvSolSpace_finite D hconst A dM hsplit
  let bV := Module.Basis.ofVectorSpace K (pvSolSpace D A dM)
  let bM := Module.Basis.ofVectorSpace L M
  have h1 : Module.finrank E (E ⊗[K] pvSolSpace D A dM) =
      Module.finrank K (pvSolSpace D A dM) := by
    have := Module.finrank_eq_nat_card_basis (bV.baseChange E)
    have := Module.finrank_eq_nat_card_basis bV
    omega
  have h2 : Module.finrank E (E ⊗[L] M) = Module.finrank L M := by
    have := Module.finrank_eq_nat_card_basis (bM.baseChange E)
    have := Module.finrank_eq_nat_card_basis bM
    omega
  rw [← h1, ← h2]
  exact LinearEquiv.finrank_eq (pvSolEvalLinearEquiv D hconst A dM hsplit)

private lemma tensorMap_injective_of_baseChange_equiv
    {E V₁ V₂ W₁ W₂ W₁₂ : Type*} [Field E] [Algebra K E]
    [AddCommGroup V₁] [Module K V₁] [Module.Finite K V₁]
    [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₂]
    [AddCommGroup W₁] [Module E W₁] [AddCommGroup W₂] [Module E W₂]
    [AddCommGroup W₁₂] [Module K W₁₂] [Module E W₁₂] [IsScalarTower K E W₁₂]
    (e₁ : E ⊗[K] V₁ ≃ₗ[E] W₁) (e₂ : E ⊗[K] V₂ ≃ₗ[E] W₂)
    (eMerge : W₁ ⊗[E] W₂ ≃ₗ[E] W₁₂)
    (f : V₁ ⊗[K] V₂ →ₗ[K] W₁₂)
    (himg : ∀ v₁ v₂, f (v₁ ⊗ₜ[K] v₂) = eMerge (e₁ ((1 : E) ⊗ₜ[K] v₁) ⊗ₜ[E] e₂ ((1 : E) ⊗ₜ[K] v₂))) :
    Function.Injective f := by
  classical
  let b₁ := Module.finBasis K V₁
  let b₂ := Module.finBasis K V₂
  let bT := b₁.tensorProduct b₂
  let b₁E := (b₁.baseChange E).map e₁
  let b₂E := (b₂.baseChange E).map e₂
  let bTE := (b₁E.tensorProduct b₂E).map eMerge
  have hbasis : ∀ ij, f (bT ij) = bTE ij := fun ⟨i, j⟩ => by
    simp only [bT, bTE, b₁E, b₂E, Module.Basis.tensorProduct_apply, Module.Basis.map_apply,
      Module.Basis.baseChange_apply]
    exact himg (b₁ i) (b₂ j)
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hsum : x = ∑ ij, bT.repr x ij • bT ij := (bT.sum_repr x).symm
  rw [hsum] at hx ⊢
  rw [map_sum] at hx
  have hval : ∑ ij, algebraMap K E (bT.repr x ij) • bTE ij = 0 := by
    refine (Finset.sum_congr rfl fun ij _ => ?_).symm.trans hx
    rw [map_smul, hbasis ij, algebraMap_smul]
  have hcoeff : ∀ ij, bT.repr x ij = 0 := fun ij => by
    have hE := Fintype.linearIndependent_iff.mp bTE.linearIndependent
      (fun ij => algebraMap K E (bT.repr x ij)) hval ij
    exact (map_eq_zero_iff (algebraMap K E) (RingHom.injective (algebraMap K E))).mp hE
  simp [hcoeff]

private lemma pvSolTensorMap_bijective [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module L M₁] [Module.Finite L M₁]
    [AddCommGroup M₂] [Module L M₂] [Module.Finite L M₂]
    (dM₁ : DiffMod K L D M₁) (dM₂ : DiffMod K L D M₂)
    (h₁ : IsSplitByPV D A dM₁) (h₂ : IsSplitByPV D A dM₂) :
    Function.Bijective (pvSolTensorMap D A dM₁ dM₂) := by
  have : Module.Finite K (pvSolSpace D A dM₁) := pvSolSpace_finite D hconst A dM₁ h₁
  have : Module.Finite K (pvSolSpace D A dM₂) := pvSolSpace_finite D hconst A dM₂ h₂
  have : Module.Finite K (pvSolSpace D A (dM₁.tensorProduct dM₂)) :=
    pvSolSpace_finite D hconst A (dM₁.tensorProduct dM₂) (isSplitByPV_tensorProduct D A h₁ h₂)
  have hcomp_inj : Function.Injective
      ((pvSolSpace D A (dM₁.tensorProduct dM₂)).subtype.comp (pvSolTensorMap D A dM₁ dM₂)) :=
    tensorMap_injective_of_baseChange_equiv
      (pvSolEvalLinearEquiv D hconst A dM₁ h₁) (pvSolEvalLinearEquiv D hconst A dM₂ h₂)
      (TensorProduct.AlgebraTensorModule.distribBaseChange L (PVFrac D A) M₁ M₂).symm
      ((pvSolSpace D A (dM₁.tensorProduct dM₂)).subtype.comp (pvSolTensorMap D A dM₁ dM₂))
      (fun v₁ v₂ => by
        rw [LinearMap.comp_apply, Submodule.coe_subtype, pvSolTensorMap_tmul,
          pvSolEvalLinearEquiv_apply, pvSolEvalLinearEquiv_apply,
          pvSolEval_tmul, pvSolEval_tmul, one_smul, one_smul])
  have hinj : Function.Injective (pvSolTensorMap D A dM₁ dM₂) := fun x y hxy =>
    hcomp_inj (by rw [LinearMap.comp_apply, LinearMap.comp_apply, hxy])
  have hfr : Module.finrank K (pvSolSpace D A dM₁ ⊗[K] pvSolSpace D A dM₂) =
      Module.finrank K (pvSolSpace D A (dM₁.tensorProduct dM₂)) := by
    rw [Module.finrank_tensorProduct, pvSolSpace_finrank D hconst A dM₁ h₁,
      pvSolSpace_finrank D hconst A dM₂ h₂,
      pvSolSpace_finrank D hconst A (dM₁.tensorProduct dM₂) (isSplitByPV_tensorProduct D A h₁ h₂),
      Module.finrank_tensorProduct]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj⟩

private noncomputable def pvSolTensorEquiv [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module L M₁] [Module.Finite L M₁]
    [AddCommGroup M₂] [Module L M₂] [Module.Finite L M₂]
    (dM₁ : DiffMod K L D M₁) (dM₂ : DiffMod K L D M₂)
    (h₁ : IsSplitByPV D A dM₁) (h₂ : IsSplitByPV D A dM₂) :
    pvSolSpace D A dM₁ ⊗[K] pvSolSpace D A dM₂ ≃ₗ[K]
      pvSolSpace D A (dM₁.tensorProduct dM₂) :=
  LinearEquiv.ofBijective (pvSolTensorMap D A dM₁ dM₂)
    (pvSolTensorMap_bijective D hconst A dM₁ dM₂ h₁ h₂)

private lemma pvSolTensorEquiv_apply [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module L M₁] [Module.Finite L M₁]
    [AddCommGroup M₂] [Module L M₂] [Module.Finite L M₂]
    (dM₁ : DiffMod K L D M₁) (dM₂ : DiffMod K L D M₂)
    (h₁ : IsSplitByPV D A dM₁) (h₂ : IsSplitByPV D A dM₂)
    (x : pvSolSpace D A dM₁ ⊗[K] pvSolSpace D A dM₂) :
    pvSolTensorEquiv D hconst A dM₁ dM₂ h₁ h₂ x = pvSolTensorMap D A dM₁ dM₂ x := rfl

private lemma pvSolTensorEquiv_gal [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module L M₁] [Module.Finite L M₁]
    [AddCommGroup M₂] [Module L M₂] [Module.Finite L M₂]
    (dM₁ : DiffMod K L D M₁) (dM₂ : DiffMod K L D M₂)
    (h₁ : IsSplitByPV D A dM₁) (h₂ : IsSplitByPV D A dM₂)
    (σ : PVGal D A) (v₁ : pvSolSpace D A dM₁) (v₂ : pvSolSpace D A dM₂) :
    pvSolTensorEquiv D hconst A dM₁ dM₂ h₁ h₂
        (pvGalSolAct D A dM₁ σ v₁ ⊗ₜ[K] pvGalSolAct D A dM₂ σ v₂) =
      pvGalSolAct D A (dM₁.tensorProduct dM₂) σ
        (pvSolTensorEquiv D hconst A dM₁ dM₂ h₁ h₂ (v₁ ⊗ₜ[K] v₂)) := by
  apply Subtype.ext
  rw [pvSolTensorEquiv_apply, pvSolTensorEquiv_apply, pvSolTensorMap_tmul, pvGalSolAct_coe,
    pvGalSolAct_coe, pvGalSolAct_coe, pvSolTensorMap_tmul]
  generalize v₁.val = z₁; generalize v₂.val = z₂
  induction z₁ using TensorProduct.inductionOn with
  | tmul f₁ m₁ =>
    induction z₂ using TensorProduct.inductionOn with
    | tmul f₂ m₂ =>
      rw [pvGalExt_tmul, pvGalExt_tmul,
        TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul,
        TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul, pvGalExt_tmul, map_mul]
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
  | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]

private noncomputable def pvDualPair {E M : Type*} [Field E] [Algebra L E]
    [AddCommGroup M] [Module L M] :
    E ⊗[L] Module.Dual L M →ₗ[E] E ⊗[L] M →ₗ[E] E :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.mk₂' E L
      (fun (f₁ : E) (α : Module.Dual L M) =>
        TensorProduct.AlgebraTensorModule.lift
          (LinearMap.mk₂' E L (fun (f₂ : E) (m : M) => f₁ * f₂ * algebraMap L E (α m))
            (fun _ _ _ => by ring)
            (fun _ _ _ => by simp only [smul_eq_mul]; ring)
            (fun _ _ _ => by rw [map_add, map_add, mul_add])
            (fun _ _ _ => by simp only [map_smul, smul_eq_mul, map_mul, Algebra.smul_def]; ring)))
      (fun _ _ _ => LinearMap.ext fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul f₂ m => simp [add_mul]
        | add x y hx hy => rw [map_add, map_add, hx, hy])
      (fun _ _ _ => LinearMap.ext fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul f₂ m => simp [smul_eq_mul, mul_assoc]
        | add x y hx hy => rw [map_add, map_add, hx, hy])
      (fun _ _ _ => LinearMap.ext fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul f₂ m => simp [mul_add]
        | add x y hx hy => rw [map_add, map_add, hx, hy])
      (fun _ _ _ => LinearMap.ext fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul f₂ m => simp [Algebra.smul_def]; ring
        | add x y hx hy => rw [map_add, map_add, hx, hy]))

private lemma pvDualPair_tmul {E M : Type*} [Field E] [Algebra L E]
    [AddCommGroup M] [Module L M] (f₁ f₂ : E) (α : Module.Dual L M) (m : M) :
    pvDualPair (L := L) (E := E) (f₁ ⊗ₜ[L] α) (f₂ ⊗ₜ[L] m) = f₁ * f₂ * algebraMap L E (α m) := rfl

private lemma pvDualPair_eq_zero_of_forall {E M : Type*} [Field E] [Algebra L E]
    [AddCommGroup M] [Module L M] [Module.Finite L M] (z : E ⊗[L] Module.Dual L M)
    (hz : ∀ u : E ⊗[L] M, pvDualPair (L := L) z u = 0) : z = 0 := by
  classical
  let bM := Module.finBasis L M
  have hz_eq : ∀ w : E ⊗[L] Module.Dual L M, w = ∑ i : Fin (Module.finrank L M),
      pvDualPair (L := L) w ((1 : E) ⊗ₜ[L] bM i) ⊗ₜ[L] bM.dualBasis i := fun w => by
    induction w using TensorProduct.inductionOn with
    | tmul f α =>
      conv_lhs => rw [← bM.dualBasis.sum_repr α, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pvDualPair_tmul, mul_one, ← TensorProduct.smul_tmul, Algebra.smul_def,
        Module.Basis.dualBasis_repr, mul_comm]
    | add x y hx hy =>
      conv_lhs => rw [hx, hy]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        rw [map_add, LinearMap.add_apply, TensorProduct.add_tmul]
  rw [hz_eq z]
  exact Finset.sum_eq_zero fun i _ => by rw [hz _, TensorProduct.zero_tmul]

private lemma pvDualPair_const [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M)
    (w : pvSolSpace D A dM.dual) (v : pvSolSpace D A dM) :
    pvDualPair (L := L) w.val v.val ∈ Set.range (algebraMap K (PVFrac D A)) := by
  apply const_eq_K_pvFrac D hconst A
  have hderiv : ∀ (z₁ : PVFrac D A ⊗[L] Module.Dual L M) (z₂ : PVFrac D A ⊗[L] M),
      pvFracDeriv D A (pvDualPair (L := L) z₁ z₂) =
        pvDualPair (L := L) (pvExtNabla D A dM.dual z₁) z₂ +
          pvDualPair (L := L) z₁ (pvExtNabla D A dM z₂) := by
    intro z₁ z₂
    induction z₁ using TensorProduct.inductionOn with
    | tmul f₁ α =>
      induction z₂ using TensorProduct.inductionOn with
      | tmul f₂ m =>
        rw [pvDualPair_tmul, pvExtNabla_tmul, pvExtNabla_tmul, map_add, LinearMap.add_apply,
          map_add, pvDualPair_tmul, pvDualPair_tmul, pvDualPair_tmul, pvDualPair_tmul,
          DiffMod.dual_nabla_apply, map_sub, (pvFracDeriv D A).leibniz, (pvFracDeriv D A).leibniz,
          pvFracDeriv_algebraMap_field]
        simp only [smul_eq_mul]; ring
      | add x y hx hy => simp only [map_add, hx, hy]; ring
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]; ring
  rw [hderiv, (mem_pvSolSpace D A dM.dual).mp w.property, (mem_pvSolSpace D A dM).mp v.property,
    map_zero, LinearMap.zero_apply, map_zero, add_zero]

private noncomputable def pvSolDualFun [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M)
    (w : pvSolSpace D A dM.dual) : Module.Dual K (pvSolSpace D A dM) where
  toFun v := (pvDualPair_const D hconst A dM w v).choose
  map_add' v₁ v₂ := RingHom.injective (algebraMap K (PVFrac D A)) (by
    rw [(pvDualPair_const D hconst A dM w (v₁ + v₂)).choose_spec, map_add,
      (pvDualPair_const D hconst A dM w v₁).choose_spec,
      (pvDualPair_const D hconst A dM w v₂).choose_spec, Submodule.coe_add, map_add])
  map_smul' c v := RingHom.injective (algebraMap K (PVFrac D A)) (by
    rw [(pvDualPair_const D hconst A dM w (c • v)).choose_spec, RingHom.id_apply,
      smul_eq_mul, map_mul, (pvDualPair_const D hconst A dM w v).choose_spec,
      Submodule.coe_smul_of_tower, ← algebraMap_smul (PVFrac D A) c v.val, map_smul,
      smul_eq_mul])

private lemma pvSolDualFun_spec [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M)
    (w : pvSolSpace D A dM.dual) (v : pvSolSpace D A dM) :
    algebraMap K (PVFrac D A) (pvSolDualFun D hconst A dM w v) = pvDualPair (L := L) w.val v.val :=
  (pvDualPair_const D hconst A dM w v).choose_spec

private noncomputable def pvSolDualMap [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M) :
    pvSolSpace D A dM.dual →ₗ[K] Module.Dual K (pvSolSpace D A dM) where
  toFun := pvSolDualFun D hconst A dM
  map_add' w₁ w₂ := LinearMap.ext fun v => RingHom.injective (algebraMap K (PVFrac D A)) (by
    rw [LinearMap.add_apply, map_add, pvSolDualFun_spec, pvSolDualFun_spec, pvSolDualFun_spec,
      Submodule.coe_add, map_add, LinearMap.add_apply])
  map_smul' c w := LinearMap.ext fun v => RingHom.injective (algebraMap K (PVFrac D A)) (by
    rw [RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul, map_mul, pvSolDualFun_spec,
      pvSolDualFun_spec, Submodule.coe_smul_of_tower, ← algebraMap_smul (PVFrac D A) c w.val,
      map_smul, LinearMap.smul_apply, smul_eq_mul])

private lemma pvSolDualMap_spec [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M)
    (w : pvSolSpace D A dM.dual) (v : pvSolSpace D A dM) :
    algebraMap K (PVFrac D A) (pvSolDualMap D hconst A dM w v) = pvDualPair (L := L) w.val v.val :=
  pvSolDualFun_spec D hconst A dM w v

private noncomputable def pvSolDualEquiv [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] [Module.Finite L M]
    (dM : DiffMod K L D M) (hsplit : IsSplitByPV D A dM) :
    pvSolSpace D A dM.dual ≃ₗ[K] Module.Dual K (pvSolSpace D A dM) := by
  let E := PVFrac D A
  let ψ := pvSolDualMap D hconst A dM
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hzero : ∀ v : pvSolSpace D A dM, pvDualPair (L := L) w.val v.val = 0 := fun v => by
      have hv := congrArg (fun f : Module.Dual K (pvSolSpace D A dM) => algebraMap K E (f v)) hw
      rw [LinearMap.zero_apply, map_zero] at hv
      exact (pvSolDualMap_spec D hconst A dM w v).symm.trans hv
    have hall : ∀ z : E ⊗[L] M, pvDualPair (L := L) w.val z = 0 := fun z => by
      obtain ⟨u, rfl⟩ := (pvSolEvalLinearEquiv D hconst A dM hsplit).surjective z
      induction u using TensorProduct.inductionOn with
      | tmul f v =>
        rw [pvSolEvalLinearEquiv_apply, pvSolEval_tmul, map_smul, hzero v, smul_zero]
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    exact Subtype.ext (pvDualPair_eq_zero_of_forall w.val hall)
  have : Module.Finite K (pvSolSpace D A dM) := pvSolSpace_finite D hconst A dM hsplit
  have : Module.Finite K (pvSolSpace D A dM.dual) :=
    pvSolSpace_finite D hconst A dM.dual (isSplitByPV_dual D hconst A hsplit)
  have hfr : Module.finrank K (pvSolSpace D A dM.dual) =
      Module.finrank K (Module.Dual K (pvSolSpace D A dM)) := by
    rw [pvSolSpace_finrank D hconst A dM.dual (isSplitByPV_dual D hconst A hsplit),
      Subspace.dual_finrank_eq, Subspace.dual_finrank_eq,
      pvSolSpace_finrank D hconst A dM hsplit]
  exact LinearEquiv.ofBijective ψ
    ⟨hψ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hψ_inj⟩

private lemma pvSolDualEquiv_gal [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] [Module.Finite L M]
    (dM : DiffMod K L D M) (hsplit : IsSplitByPV D A dM)
    (σ : PVGal D A) (w : pvSolSpace D A dM.dual) (v : pvSolSpace D A dM) :
    pvSolDualEquiv D hconst A dM hsplit (pvGalSolAct D A dM.dual σ w) v =
      pvSolDualEquiv D hconst A dM hsplit w (pvGalSolAct D A dM σ⁻¹ v) := by
  let E := PVFrac D A
  apply RingHom.injective (algebraMap K E)
  have h1 : ∀ (z₁ : E ⊗[L] Module.Dual L M) (z₂ : E ⊗[L] M),
      pvGalFrac D A σ (pvDualPair (L := L) z₁ z₂) =
        pvDualPair (L := L) (pvGalExt D A σ z₁) (pvGalExt D A σ z₂) := by
    intro z₁ z₂
    induction z₁ using TensorProduct.inductionOn with
    | tmul f₁ α =>
      induction z₂ using TensorProduct.inductionOn with
      | tmul f₂ m =>
        rw [pvGalExt_tmul, pvGalExt_tmul, pvDualPair_tmul, pvDualPair_tmul, map_mul, map_mul,
          AlgEquiv.commutes]
      | add x y hx hy => simp only [map_add, hx, hy]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  have hfix : ∀ c : K, pvGalFrac D A σ (algebraMap K E c) = algebraMap K E c := fun c => by
    rw [IsScalarTower.algebraMap_apply K L E, AlgEquiv.commutes]
  have hinv : pvGalExt D A σ (pvGalExt D A σ⁻¹ v.val) = v.val := by
    have hmul : pvGalSolHom D A dM σ (pvGalSolHom D A dM σ⁻¹ v) = v := by
      have h' : (pvGalSolHom D A dM σ * pvGalSolHom D A dM σ⁻¹) v = v := by
        rw [← map_mul, mul_inv_cancel, map_one]; rfl
      exact h'
    have hval := congrArg Subtype.val hmul
    simpa only [pvGalSolHom_apply, pvGalSolAct_coe] using hval
  have hL : algebraMap K E
      (pvSolDualEquiv D hconst A dM hsplit (pvGalSolAct D A dM.dual σ w) v) =
      pvDualPair (L := L) (pvGalSolAct D A dM.dual σ w).val v.val :=
    pvSolDualMap_spec D hconst A dM (pvGalSolAct D A dM.dual σ w) v
  have hR : algebraMap K E
      (pvSolDualEquiv D hconst A dM hsplit w (pvGalSolAct D A dM σ⁻¹ v)) =
      pvDualPair (L := L) w.val (pvGalSolAct D A dM σ⁻¹ v).val :=
    pvSolDualMap_spec D hconst A dM w (pvGalSolAct D A dM σ⁻¹ v)
  rw [hL, ← hfix (pvSolDualEquiv D hconst A dM hsplit w (pvGalSolAct D A dM σ⁻¹ v)), hR,
    pvGalSolAct_coe, pvGalSolAct_coe, h1 w.val (pvGalExt D A σ⁻¹ v.val), hinv]

private lemma pvMatrixAlgRep_semisimple_of_diff [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (hss : IsDiffSemisimple (DiffMod.ofMatrix D A)) :
    IsGroupRepSemisimple (pvMatrixAlgRep D hconst A).toGroupHom := by
  have hgal : IsGroupRepSemisimple (pvGalSolHom D A (DiffMod.ofMatrix D A)) :=
    (isDiffSemisimple_iff_galoisRepSemisimple D hconst A (DiffMod.ofMatrix D A)
      (isSplitByPV_ofMatrix D A)).mp hss
  have hhom : (pvMatrixAlgRep D hconst A).toGroupHom.comp
      (pvGalEquivAffinePt D hconst A).toMonoidHom = pvGalSolHom D A (DiffMod.ofMatrix D A) := by
    refine MonoidHom.ext fun σ => LinearEquiv.ext fun v => ?_
    rw [MonoidHom.comp_apply, AlgGroupRep.toGroupHom_apply, pvGalSolHom_apply]
    exact pvMatrixAlgRep_actLin D hconst A σ v
  exact (isGroupRepSemisimple_of_mulEquiv (pvGalEquivAffinePt D hconst A)).mp (hhom ▸ hgal)

private noncomputable def pvDiffSubmoduleEmb [CharZero K] {n : ℕ}
    (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M) (N : DiffSubmodule dM) :
    pvSolSpace D A N.restrict →ₗ[K] pvSolSpace D A dM :=
  let ι : PVFrac D A ⊗[L] N.toSubmodule →ₗ[PVFrac D A] PVFrac D A ⊗[L] M :=
    TensorProduct.AlgebraTensorModule.map (LinearMap.id (R := PVFrac D A)) N.toSubmodule.subtype
  { toFun := fun v => ⟨ι v.val, by
      rw [mem_pvSolSpace]
      have h1 : ∀ z : PVFrac D A ⊗[L] N.toSubmodule,
          pvExtNabla D A dM (ι z) = ι (pvExtNabla D A N.restrict z) := fun z => by
        induction z using TensorProduct.inductionOn with
        | tmul f x =>
          change pvExtNabla D A dM (f ⊗ₜ[L] x.val) = ι (pvExtNabla D A N.restrict (f ⊗ₜ[L] x))
          rw [pvExtNabla_tmul, pvExtNabla_tmul, map_add]; rfl
        | add x y hx hy => simp only [map_add, hx, hy]
      rw [h1, (mem_pvSolSpace D A N.restrict).mp v.property, map_zero]⟩
    map_add' := fun _ _ => Subtype.ext (map_add ι _ _)
    map_smul' := fun c v => Subtype.ext (by
      change ι (c • v.val) = c • ι v.val
      rw [← algebraMap_smul (PVFrac D A) c v.val, map_smul, algebraMap_smul]) }

private lemma pvDiffSubmoduleEmb_gal [CharZero K] {n : ℕ}
    (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M) (N : DiffSubmodule dM)
    (σ : PVGal D A) (v : pvSolSpace D A N.restrict) :
    pvDiffSubmoduleEmb D A dM N (pvGalSolAct D A N.restrict σ v) =
      pvGalSolAct D A dM σ (pvDiffSubmoduleEmb D A dM N v) := by
  let ι : PVFrac D A ⊗[L] N.toSubmodule →ₗ[PVFrac D A] PVFrac D A ⊗[L] M :=
    TensorProduct.AlgebraTensorModule.map (LinearMap.id (R := PVFrac D A)) N.toSubmodule.subtype
  apply Subtype.ext
  change ι (pvGalSolAct D A N.restrict σ v).val =
    (pvGalSolAct D A dM σ (pvDiffSubmoduleEmb D A dM N v)).val
  rw [pvGalSolAct_coe, pvGalSolAct_coe]
  change ι (pvGalExt D A σ v.val) = pvGalExt D A σ (ι v.val)
  generalize v.val = z
  induction z using TensorProduct.inductionOn with
  | tmul f x =>
    rw [pvGalExt_tmul]
    change pvGalFrac D A σ f ⊗ₜ[L] x.val = pvGalExt D A σ (f ⊗ₜ[L] x.val)
    rw [pvGalExt_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

private lemma pvDiffSubmoduleEmb_injective [CharZero K] {n : ℕ}
    (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M) (N : DiffSubmodule dM) :
    Function.Injective (pvDiffSubmoduleEmb D A dM N) := by
  classical
  let E := PVFrac D A
  let ι : E ⊗[L] N.toSubmodule →ₗ[E] E ⊗[L] M :=
    TensorProduct.AlgebraTensorModule.map (LinearMap.id (R := E)) N.toSubmodule.subtype
  obtain ⟨N', hNN'⟩ := Submodule.exists_isCompl N.toSubmodule
  let prE : E ⊗[L] M →ₗ[E] E ⊗[L] N.toSubmodule :=
    TensorProduct.AlgebraTensorModule.map (LinearMap.id (R := E))
      (N.toSubmodule.projectionOnto N' hNN')
  have hleft : ∀ u : E ⊗[L] N.toSubmodule, prE (ι u) = u := fun u => by
    induction u using TensorProduct.inductionOn with
    | tmul f a =>
      change f ⊗ₜ[L] N.toSubmodule.projectionOnto N' hNN' a.val = f ⊗ₜ[L] a
      rw [Submodule.projectionOnto_apply_left hNN']
    | add a b ha hb => simp only [map_add, ha, hb]
  intro x y hxy
  apply Subtype.ext
  have h1 := congrArg (fun v : pvSolSpace D A dM => prE v.val) hxy
  change prE (ι x.val) = prE (ι y.val) at h1
  rw [hleft, hleft] at h1
  exact h1

private lemma pvDiffSubmoduleEmb_range [CharZero K] {n : ℕ}
    (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M) (N : DiffSubmodule dM) :
    LinearMap.range (pvDiffSubmoduleEmb D A dM N) = pvDiffSubspace D A dM N := by
  classical
  let E := PVFrac D A
  let ι : E ⊗[L] N.toSubmodule →ₗ[E] E ⊗[L] M :=
    TensorProduct.AlgebraTensorModule.map (LinearMap.id (R := E)) N.toSubmodule.subtype
  obtain ⟨N', hNN'⟩ := Submodule.exists_isCompl N.toSubmodule
  let prE : E ⊗[L] M →ₗ[E] E ⊗[L] N.toSubmodule :=
    TensorProduct.AlgebraTensorModule.map (LinearMap.id (R := E))
      (N.toSubmodule.projectionOnto N' hNN')
  have hleft : ∀ u : E ⊗[L] N.toSubmodule, prE (ι u) = u := fun u => by
    induction u using TensorProduct.inductionOn with
    | tmul f a =>
      change f ⊗ₜ[L] N.toSubmodule.projectionOnto N' hNN' a.val = f ⊗ₜ[L] a
      rw [Submodule.projectionOnto_apply_left hNN']
    | add a b ha hb => simp only [map_add, ha, hb]
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [mem_pvDiffSubspace]
    change ι v.val ∈ Submodule.span E ((fun m : M => (1 : E) ⊗ₜ[L] m) '' (N.toSubmodule : Set M))
    generalize v.val = z
    induction z using TensorProduct.inductionOn with
    | tmul f x =>
      change f ⊗ₜ[L] x.val ∈ _
      rw [show f ⊗ₜ[L] x.val = f • ((1 : E) ⊗ₜ[L] x.val) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.val, x.property, rfl⟩)
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro w hw
    rw [mem_pvDiffSubspace] at hw
    have hmem : w.val ∈ LinearMap.range ι := by
      refine Submodule.span_induction (fun _ hm => ?_) (zero_mem _)
        (fun _ _ _ _ hx hy => add_mem hx hy) (fun f _ _ hx => Submodule.smul_mem _ f hx) hw
      rcases hm with ⟨m, hmN, rfl⟩
      exact ⟨(1 : E) ⊗ₜ[L] ⟨m, hmN⟩, rfl⟩
    rcases hmem with ⟨z, hz⟩
    have hz_sol : z ∈ pvSolSpace D A N.restrict := by
      rw [mem_pvSolSpace]
      apply Function.LeftInverse.injective hleft
      rw [map_zero]
      have h1 : ∀ u : E ⊗[L] N.toSubmodule,
          ι (pvExtNabla D A N.restrict u) = pvExtNabla D A dM (ι u) := fun u => by
        induction u using TensorProduct.inductionOn with
        | tmul f x =>
          change ι (pvExtNabla D A N.restrict (f ⊗ₜ[L] x)) = pvExtNabla D A dM (f ⊗ₜ[L] x.val)
          rw [pvExtNabla_tmul, pvExtNabla_tmul, map_add]; rfl
        | add x y hx hy => simp only [map_add, hx, hy]
      rw [h1 z, hz, (mem_pvSolSpace D A dM).mp w.property]
    exact ⟨⟨z, hz_sol⟩, Subtype.ext hz⟩

private noncomputable def pvDiffSubmoduleEquiv [CharZero K] {n : ℕ}
    (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M) (N : DiffSubmodule dM) :
    pvSolSpace D A N.restrict ≃ₗ[K] pvDiffSubspace D A dM N :=
  (LinearEquiv.ofInjective (pvDiffSubmoduleEmb D A dM N)
    (pvDiffSubmoduleEmb_injective D A dM N)).trans
    (LinearEquiv.ofEq _ _ (pvDiffSubmoduleEmb_range D A dM N))

private lemma pvDiffSubmoduleEquiv_coe [CharZero K] {n : ℕ}
    (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M) (N : DiffSubmodule dM)
    (v : pvSolSpace D A N.restrict) :
    (pvDiffSubmoduleEquiv D A dM N v).val = pvDiffSubmoduleEmb D A dM N v := rfl

private lemma pvDiffSubmoduleEquiv_gal [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    [Algebra.FiniteType K (pvHopfAlg D A)] [IsReduced (pvHopfAlg D A)]
    (N : DiffSubmodule (DiffMod.ofMatrix D A))
    (hinv : IsGroupInv (pvMatrixAlgRep D hconst A).toGroupHom
      (pvDiffSubspace D A (DiffMod.ofMatrix D A) N))
    (σ : PVGal D A) (v : pvSolSpace D A N.restrict) :
    pvDiffSubmoduleEquiv D A (DiffMod.ofMatrix D A) N (pvGalSolHom D A N.restrict σ v) =
      ((pvMatrixAlgRep D hconst A).restrictSubmodule
        (pvDiffSubspace D A (DiffMod.ofMatrix D A) N) hinv).actLin
          (pvGalEquivAffinePt D hconst A σ)
          (pvDiffSubmoduleEquiv D A (DiffMod.ofMatrix D A) N v) := by
  apply Subtype.ext
  rw [AlgGroupRep.restrictSubmodule_actLin, pvDiffSubmoduleEquiv_coe,
    pvDiffSubmoduleEquiv_coe, pvMatrixAlgRep_actLin, pvGalSolHom_apply]
  exact pvDiffSubmoduleEmb_gal D A (DiffMod.ofMatrix D A) N σ v

private lemma algGroupRep_restrictSubmodule_tensor_semisimple [CharZero K] [IsAlgClosed K]
    {H : Type*} [CommRing H] [Algebra K H]
    (G : AffineGroupAlg K H) [Algebra.FiniteType K H] [IsReduced H]
    {V₀ V₁ V₂ V₃ Γ : Type*} [Group Γ]
    [AddCommGroup V₀] [Module K V₀] [Module.Finite K V₀]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup V₃] [Module K V₃]
    (eG : Γ ≃* AffineGroupPt G)
    (rep₀ : AlgGroupRep G V₀)
    (hfaith : ∀ δ : PointDeriv G.idCompHopf,
      (∀ v : V₀, rep₀.restrictIdComp.lieAct δ v = 0) → δ = 0)
    (hrep₀_ss : IsGroupRepSemisimple rep₀.toGroupHom)
    (W₁ W₂ : Submodule K V₀)
    (hW₁ : IsGroupInv rep₀.toGroupHom W₁) (hW₂ : IsGroupInv rep₀.toGroupHom W₂)
    (ρ₁ : Γ →* (V₁ ≃ₗ[K] V₁)) (ρ₂ : Γ →* (V₂ ≃ₗ[K] V₂)) (ρ₃ : Γ →* (V₃ ≃ₗ[K] V₃))
    (eW₁ : V₁ ≃ₗ[K] W₁) (eW₂ : V₂ ≃ₗ[K] W₂) (eTens : (V₁ ⊗[K] V₂) ≃ₗ[K] V₃)
    (heW₁ : ∀ g v, eW₁ (ρ₁ g v) = (rep₀.restrictSubmodule W₁ hW₁).actLin (eG g) (eW₁ v))
    (heW₂ : ∀ g v, eW₂ (ρ₂ g v) = (rep₀.restrictSubmodule W₂ hW₂).actLin (eG g) (eW₂ v))
    (heTens : ∀ g v₁ v₂, eTens (ρ₁ g v₁ ⊗ₜ[K] ρ₂ g v₂) = ρ₃ g (eTens (v₁ ⊗ₜ[K] v₂)))
    (h1 : IsGroupRepSemisimple ρ₁) (h2 : IsGroupRepSemisimple ρ₂) :
    IsGroupRepSemisimple ρ₃ := by
  let rep₁ := rep₀.restrictSubmodule W₁ hW₁
  let rep₂ := rep₀.restrictSubmodule W₂ hW₂
  have hrep₁_ss : IsGroupRepSemisimple rep₁.toGroupHom :=
    (isGroupRepSemisimple_of_mulEquiv eG).mp (isGroupRepSemisimple_of_equiv eW₁ (fun g v => by
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, AlgGroupRep.toGroupHom_apply]
      exact heW₁ g v) h1)
  have hrep₂_ss : IsGroupRepSemisimple rep₂.toGroupHom :=
    (isGroupRepSemisimple_of_mulEquiv eG).mp (isGroupRepSemisimple_of_equiv eW₂ (fun g v => by
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, AlgGroupRep.toGroupHom_apply]
      exact heW₂ g v) h2)
  have htens_ss : IsGroupRepSemisimple (rep₁.tensor rep₂).toGroupHom :=
    algGroupRep_tensor_semisimple rep₀ rep₁ rep₂ hfaith hrep₀_ss hrep₁_ss hrep₂_ss
  let eAll := (TensorProduct.congr eW₁.symm eW₂.symm).trans eTens
  have heAll : ∀ (g : Γ) (t : W₁ ⊗[K] W₂),
      eAll (((rep₁.tensor rep₂).toGroupHom.comp eG.toMonoidHom) g t) = ρ₃ g (eAll t) := by
    intro g t
    induction t using TensorProduct.inductionOn with
    | tmul w₁ w₂ =>
      have hact : ((rep₁.tensor rep₂).toGroupHom.comp eG.toMonoidHom) g (w₁ ⊗ₜ[K] w₂) =
          rep₁.actLin (eG g) w₁ ⊗ₜ[K] rep₂.actLin (eG g) w₂ := by
        rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, AlgGroupRep.toGroupHom_apply,
          AlgGroupRep.tensor_actLin]
      rw [hact]
      change eTens (eW₁.symm (rep₁.actLin (eG g) w₁) ⊗ₜ[K] eW₂.symm (rep₂.actLin (eG g) w₂)) =
        ρ₃ g (eTens (eW₁.symm w₁ ⊗ₜ[K] eW₂.symm w₂))
      have h1' : eW₁.symm (rep₁.actLin (eG g) w₁) = ρ₁ g (eW₁.symm w₁) := eW₁.injective (by
        rw [eW₁.apply_symm_apply, heW₁ g (eW₁.symm w₁), eW₁.apply_symm_apply])
      have h2' : eW₂.symm (rep₂.actLin (eG g) w₂) = ρ₂ g (eW₂.symm w₂) := eW₂.injective (by
        rw [eW₂.apply_symm_apply, heW₂ g (eW₂.symm w₂), eW₂.apply_symm_apply])
      rw [h1', h2', heTens]
    | add x y hx hy => simp only [map_add, hx, hy]
  exact isGroupRepSemisimple_of_equiv eAll heAll
    ((isGroupRepSemisimple_of_mulEquiv eG).mpr htens_ss)

private noncomputable def prodMatrixEquiv (n₁ n₂ : ℕ) :
    ((Fin n₁ → L) × (Fin n₂ → L)) ≃ₗ[L] (Fin (n₁ + n₂) → L) where
  toFun p i := Sum.elim p.1 p.2 (finSumFinEquiv.symm i)
  invFun v := (fun i => v (finSumFinEquiv (Sum.inl i)),
    fun j => v (finSumFinEquiv (Sum.inr j)))
  left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun _ => by simp) (funext fun _ => by simp)
  right_inv v := funext fun i => by
    have hs := finSumFinEquiv.apply_symm_apply i
    cases h : finSumFinEquiv.symm i with
    | inl a => rw [h] at hs; simp [← hs]
    | inr b => rw [h] at hs; simp [← hs]
  map_add' _ _ := funext fun i => by cases h : finSumFinEquiv.symm i <;> simp [h]
  map_smul' _ _ := funext fun i => by cases h : finSumFinEquiv.symm i <;> simp [h]

private lemma prodMatrixEquiv_nabla (D : Derivation K L L) {n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin n₁) (Fin n₁) L) (A₂ : Matrix (Fin n₂) (Fin n₂) L)
    (p : (Fin n₁ → L) × (Fin n₂ → L)) :
    prodMatrixEquiv (L := L) n₁ n₂
        (((DiffMod.ofMatrix D A₁).prod (DiffMod.ofMatrix D A₂)).nabla p) =
      (DiffMod.ofMatrix D
        ((Matrix.fromBlocks A₁ 0 0 A₂).reindex finSumFinEquiv finSumFinEquiv)).nabla
          (prodMatrixEquiv (L := L) n₁ n₂ p) := by
  rcases p with ⟨u, v⟩
  ext i
  rw [DiffMod.ofMatrix_nabla]
  let A := (Matrix.fromBlocks A₁ 0 0 A₂).reindex finSumFinEquiv finSumFinEquiv
  have hsum : ∑ j : Fin (n₁ + n₂), A i j * prodMatrixEquiv (L := L) n₁ n₂ (u, v) j =
      ∑ s : Fin n₁ ⊕ Fin n₂,
        Matrix.fromBlocks A₁ 0 0 A₂ (finSumFinEquiv.symm i) s * Sum.elim u v s := by
    rw [← finSumFinEquiv.sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    change Matrix.fromBlocks A₁ 0 0 A₂ (finSumFinEquiv.symm i)
      (finSumFinEquiv.symm (finSumFinEquiv s)) *
      Sum.elim u v (finSumFinEquiv.symm (finSumFinEquiv s)) = _
    rw [Equiv.symm_apply_apply]
  rw [hsum, Fintype.sum_sum_type]
  cases hi : finSumFinEquiv.symm i with
  | inl a =>
    change Sum.elim ((DiffMod.ofMatrix D A₁).nabla u) ((DiffMod.ofMatrix D A₂).nabla v)
        (finSumFinEquiv.symm i) =
      D (Sum.elim u v (finSumFinEquiv.symm i)) - _
    rw [hi]
    simp only [Sum.elim_inl, DiffMod.ofMatrix_nabla, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  | inr b =>
    change Sum.elim ((DiffMod.ofMatrix D A₁).nabla u) ((DiffMod.ofMatrix D A₂).nabla v)
        (finSumFinEquiv.symm i) =
      D (Sum.elim u v (finSumFinEquiv.symm i)) - _
    rw [hi]
    simp only [Sum.elim_inr, DiffMod.ofMatrix_nabla, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]

private lemma isDiffSemisimple_tensorProduct_of_submodules [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (hss0 : IsDiffSemisimple (DiffMod.ofMatrix D A))
    (N₁ N₂ : DiffSubmodule (DiffMod.ofMatrix D A))
    (hN₁ : IsDiffSemisimple N₁.restrict) (hN₂ : IsDiffSemisimple N₂.restrict) :
    IsDiffSemisimple (N₁.restrict.tensorProduct N₂.restrict) := by
  classical
  have hsplitN₁ : IsSplitByPV D A N₁.restrict :=
    isSplitByPV_diffSubmodule D hconst A (isSplitByPV_ofMatrix D A) N₁
  have hsplitN₂ : IsSplitByPV D A N₂.restrict :=
    isSplitByPV_diffSubmodule D hconst A (isSplitByPV_ofMatrix D A) N₂
  have : Algebra.FiniteType K (pvHopfAlg D A) := pvHopfAlg_finiteType D hconst A
  have : IsReduced (pvHopfAlg D A) := pvHopfAlg_isReduced D A
  let rep₀ := pvMatrixAlgRep D hconst A
  have : Module.Finite K (pvSolSpace D A (DiffMod.ofMatrix D A)) :=
    Module.Finite.of_basis (pvMatrixSolBasis D hconst A)
  have hrep₀_ss : IsGroupRepSemisimple rep₀.toGroupHom :=
    pvMatrixAlgRep_semisimple_of_diff D hconst A hss0
  have hW_inv : ∀ N : DiffSubmodule (DiffMod.ofMatrix D A),
      IsGroupInv rep₀.toGroupHom (pvDiffSubspace D A (DiffMod.ofMatrix D A) N) :=
    fun N g v hv => by
      let σ := (pvGalEquivAffinePt D hconst A).symm g
      have hg_eq : pvGalEquivAffinePt D hconst A σ = g := MulEquiv.apply_symm_apply _ g
      rw [← hg_eq, AlgGroupRep.toGroupHom_apply, pvMatrixAlgRep_actLin]
      simpa only [pvGalSolHom_apply] using
        pvDiffSubspace_inv D A (DiffMod.ofMatrix D A) N σ v hv
  refine (isDiffSemisimple_iff_galoisRepSemisimple D hconst A
      (N₁.restrict.tensorProduct N₂.restrict)
      (isSplitByPV_tensorProduct D A hsplitN₁ hsplitN₂)).mpr ?_
  exact algGroupRep_restrictSubmodule_tensor_semisimple (pvAffineGroupAlg D hconst A)
    (pvGalEquivAffinePt D hconst A) rep₀ (pvMatrixAlgRep_faithful_lie D hconst A) hrep₀_ss
    (pvDiffSubspace D A (DiffMod.ofMatrix D A) N₁)
    (pvDiffSubspace D A (DiffMod.ofMatrix D A) N₂)
    (hW_inv N₁) (hW_inv N₂)
    (pvGalSolHom D A N₁.restrict) (pvGalSolHom D A N₂.restrict)
    (pvGalSolHom D A (N₁.restrict.tensorProduct N₂.restrict))
    (pvDiffSubmoduleEquiv D A (DiffMod.ofMatrix D A) N₁)
    (pvDiffSubmoduleEquiv D A (DiffMod.ofMatrix D A) N₂)
    (pvSolTensorEquiv D hconst A N₁.restrict N₂.restrict hsplitN₁ hsplitN₂)
    (pvDiffSubmoduleEquiv_gal D hconst A N₁ (hW_inv N₁))
    (pvDiffSubmoduleEquiv_gal D hconst A N₂ (hW_inv N₂))
    (fun g v₁ v₂ => by
      simp only [pvGalSolHom_apply]
      exact pvSolTensorEquiv_gal D hconst A N₁.restrict N₂.restrict hsplitN₁ hsplitN₂ g v₁ v₂)
    ((isDiffSemisimple_iff_galoisRepSemisimple D hconst A N₁.restrict hsplitN₁).mp hN₁)
    ((isDiffSemisimple_iff_galoisRepSemisimple D hconst A N₂.restrict hsplitN₂).mp hN₂)

/-- **Chevalley–Picard–Vessiot Tensor-Product Semisimplicity Theorem**: over a differential field
`(L, D)` whose field of constants `K` is algebraically closed of characteristic zero, the tensor
product of any two finite-dimensional semisimple differential modules is semisimple. -/
theorem isDiffSemisimple_tensorProduct [CharZero K] [IsAlgClosed K]
    {D : Derivation K L L} (hconst : IsConstField K L D)
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module L M₁] [Module.Finite L M₁]
    [AddCommGroup M₂] [Module L M₂] [Module.Finite L M₂]
    {dM₁ : DiffMod K L D M₁} {dM₂ : DiffMod K L D M₂}
    (h₁ : IsDiffSemisimple dM₁) (h₂ : IsDiffSemisimple dM₂) :
    IsDiffSemisimple (dM₁.tensorProduct dM₂) := by
  classical
  let b₁ : Module.Basis (Fin (Module.finrank L M₁)) L M₁ := Module.finBasis L M₁
  let b₂ : Module.Basis (Fin (Module.finrank L M₂)) L M₂ := Module.finBasis L M₂
  let n₁ := Module.finrank L M₁
  let n₂ := Module.finrank L M₂
  let A₁ : Matrix (Fin n₁) (Fin n₁) L := dM₁.toMatrix b₁
  let A₂ : Matrix (Fin n₂) (Fin n₂) L := dM₂.toMatrix b₂
  let A : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) L :=
    (Matrix.fromBlocks A₁ 0 0 A₂).reindex finSumFinEquiv finSumFinEquiv
  let e₁ : M₁ ≃ₗ[L] (Fin n₁ → L) := b₁.equivFun
  let e₂ : M₂ ≃ₗ[L] (Fin n₂ → L) := b₂.equivFun
  have he₁ : ∀ m : M₁, e₁ (dM₁.nabla m) = (DiffMod.ofMatrix D A₁).nabla (e₁ m) := fun m => by
    ext i; exact dM₁.repr_nabla_eq_ofMatrix b₁ m i
  have he₂ : ∀ m : M₂, e₂ (dM₂.nabla m) = (DiffMod.ofMatrix D A₂).nabla (e₂ m) := fun m => by
    ext i; exact dM₂.repr_nabla_eq_ofMatrix b₂ m i
  let eAll : (M₁ × M₂) ≃ₗ[L] (Fin (n₁ + n₂) → L) :=
    (LinearEquiv.prodCongr e₁ e₂).trans (prodMatrixEquiv (L := L) n₁ n₂)
  have heAll : ∀ p : M₁ × M₂, eAll ((dM₁.prod dM₂).nabla p) =
      (DiffMod.ofMatrix D A).nabla (eAll p) := fun ⟨m₁, m₂⟩ => by
    change prodMatrixEquiv (L := L) n₁ n₂ (e₁ (dM₁.nabla m₁), e₂ (dM₂.nabla m₂)) = _
    rw [he₁ m₁, he₂ m₂]
    exact prodMatrixEquiv_nabla D A₁ A₂ (e₁ m₁, e₂ m₂)
  have hss0 : IsDiffSemisimple (DiffMod.ofMatrix D A) :=
    isDiffSemisimple_of_diffEquiv eAll heAll (isDiffSemisimple_prod h₁ h₂)
  let N₁ : DiffSubmodule (DiffMod.ofMatrix D A) :=
    { toSubmodule := LinearMap.range (eAll.toLinearMap.comp (LinearMap.inl L M₁ M₂))
      nabla_mem' := by
        rintro _ ⟨m₁, rfl⟩
        exact ⟨dM₁.nabla m₁, by
          have h := heAll (m₁, 0)
          simpa [DiffMod.prod_nabla] using h⟩ }
  let N₂ : DiffSubmodule (DiffMod.ofMatrix D A) :=
    { toSubmodule := LinearMap.range (eAll.toLinearMap.comp (LinearMap.inr L M₁ M₂))
      nabla_mem' := by
        rintro _ ⟨m₂, rfl⟩
        exact ⟨dM₂.nabla m₂, by
          have h := heAll (0, m₂)
          simpa [DiffMod.prod_nabla] using h⟩ }
  let eN₁ : M₁ ≃ₗ[L] N₁.toSubmodule :=
    LinearEquiv.ofInjective (eAll.toLinearMap.comp (LinearMap.inl L M₁ M₂))
      (eAll.injective.comp LinearMap.inl_injective)
  let eN₂ : M₂ ≃ₗ[L] N₂.toSubmodule :=
    LinearEquiv.ofInjective (eAll.toLinearMap.comp (LinearMap.inr L M₁ M₂))
      (eAll.injective.comp LinearMap.inr_injective)
  have heN₁ : ∀ m : M₁, eN₁ (dM₁.nabla m) = N₁.restrict.nabla (eN₁ m) := fun m => Subtype.ext (by
    change eAll (dM₁.nabla m, 0) = (DiffMod.ofMatrix D A).nabla (eAll (m, 0))
    simpa [DiffMod.prod_nabla] using heAll (m, 0))
  have heN₂ : ∀ m : M₂, eN₂ (dM₂.nabla m) = N₂.restrict.nabla (eN₂ m) := fun m => Subtype.ext (by
    change eAll (0, dM₂.nabla m) = (DiffMod.ofMatrix D A).nabla (eAll (0, m))
    simpa [DiffMod.prod_nabla] using heAll (0, m))
  have hssN12 : IsDiffSemisimple (N₁.restrict.tensorProduct N₂.restrict) :=
    isDiffSemisimple_tensorProduct_of_submodules D hconst A hss0 N₁ N₂
      (isDiffSemisimple_of_diffEquiv eN₁ heN₁ h₁) (isDiffSemisimple_of_diffEquiv eN₂ heN₂ h₂)
  refine isDiffSemisimple_of_diffEquiv (TensorProduct.congr eN₁.symm eN₂.symm) (fun z => ?_) hssN12
  induction z using TensorProduct.inductionOn with
  | tmul x₁ x₂ =>
    rw [DiffMod.tensorProduct_nabla_tmul, TensorProduct.congr_tmul,
      DiffMod.tensorProduct_nabla_tmul]
    have h1s : eN₁.symm (N₁.restrict.nabla x₁) = dM₁.nabla (eN₁.symm x₁) :=
      eN₁.injective (by rw [eN₁.apply_symm_apply, heN₁, eN₁.apply_symm_apply])
    have h2s : eN₂.symm (N₂.restrict.nabla x₂) = dM₂.nabla (eN₂.symm x₂) :=
      eN₂.injective (by rw [eN₂.apply_symm_apply, heN₂, eN₂.apply_symm_apply])
    rw [map_add, TensorProduct.congr_tmul, TensorProduct.congr_tmul, h1s, h2s]
  | add x y hx hy => simp only [map_add, hx, hy]

private lemma isDiffSemisimple_dual_ofMatrix [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (hss0 : IsDiffSemisimple (DiffMod.ofMatrix D A)) :
    IsDiffSemisimple (DiffMod.ofMatrix D A).dual := by
  classical
  have : Algebra.FiniteType K (pvHopfAlg D A) := pvHopfAlg_finiteType D hconst A
  let rep₀ := pvMatrixAlgRep D hconst A
  have : Module.Finite K (pvSolSpace D A (DiffMod.ofMatrix D A)) :=
    Module.Finite.of_basis (pvMatrixSolBasis D hconst A)
  have hrep₀_ss : IsGroupRepSemisimple rep₀.toGroupHom :=
    pvMatrixAlgRep_semisimple_of_diff D hconst A hss0
  have hdual_ss : IsGroupRepSemisimple rep₀.dual.toGroupHom :=
    algGroupRep_dual_semisimple rep₀ rep₀ (pvMatrixAlgRep_faithful_lie D hconst A) hrep₀_ss hrep₀_ss
  let eDual := (pvSolDualEquiv D hconst A (DiffMod.ofMatrix D A) (isSplitByPV_ofMatrix D A)).symm
  have heDual_gal : ∀ (σ : PVGal D A) (φ : Module.Dual K (pvSolSpace D A (DiffMod.ofMatrix D A))),
      eDual ((rep₀.dual.toGroupHom.comp (pvGalEquivAffinePt D hconst A).toMonoidHom) σ φ) =
        pvGalSolHom D A (DiffMod.ofMatrix D A).dual σ (eDual φ) := fun σ φ => by
    apply (pvSolDualEquiv D hconst A (DiffMod.ofMatrix D A) (isSplitByPV_ofMatrix D A)).injective
    ext v
    have hL : (pvSolDualEquiv D hconst A (DiffMod.ofMatrix D A) (isSplitByPV_ofMatrix D A))
        (eDual ((rep₀.dual.toGroupHom.comp (pvGalEquivAffinePt D hconst A).toMonoidHom) σ φ)) v =
        φ (pvGalSolAct D A (DiffMod.ofMatrix D A) σ⁻¹ v) := by
      rw [LinearEquiv.apply_symm_apply, MonoidHom.comp_apply, AlgGroupRep.toGroupHom_apply,
        AlgGroupRep.dual_actLin, ← map_inv, MulEquiv.coe_toMonoidHom, pvMatrixAlgRep_actLin]
    have hR : (pvSolDualEquiv D hconst A (DiffMod.ofMatrix D A) (isSplitByPV_ofMatrix D A))
        (pvGalSolHom D A (DiffMod.ofMatrix D A).dual σ (eDual φ)) v =
        φ (pvGalSolAct D A (DiffMod.ofMatrix D A) σ⁻¹ v) := by
      rw [pvGalSolHom_apply, pvSolDualEquiv_gal, LinearEquiv.apply_symm_apply]
    exact hL.trans hR.symm
  exact (isDiffSemisimple_iff_galoisRepSemisimple D hconst A (DiffMod.ofMatrix D A).dual
      (isSplitByPV_dual D hconst A (isSplitByPV_ofMatrix D A))).mpr
    (isGroupRepSemisimple_of_equiv eDual heDual_gal
      ((isGroupRepSemisimple_of_mulEquiv (pvGalEquivAffinePt D hconst A)).mpr hdual_ss))

/-- **Chevalley–Picard–Vessiot Dual Semisimplicity Theorem**: over a differential field `(L, D)`
whose field of constants `K` is algebraically closed of characteristic zero, the dual of any
finite-dimensional semisimple differential module is semisimple. -/
theorem isDiffSemisimple_dual [CharZero K] [IsAlgClosed K]
    {D : Derivation K L L} (hconst : IsConstField K L D)
    {M : Type*} [AddCommGroup M] [Module L M] [Module.Finite L M]
    {dM : DiffMod K L D M} (hM : IsDiffSemisimple dM) :
    IsDiffSemisimple dM.dual := by
  classical
  let n := Module.finrank L M
  let b : Module.Basis (Fin n) L M := Module.finBasis L M
  let A : Matrix (Fin n) (Fin n) L := dM.toMatrix b
  let e : M ≃ₗ[L] (Fin n → L) := b.equivFun
  have he : ∀ m : M, e (dM.nabla m) = (DiffMod.ofMatrix D A).nabla (e m) := fun m => by
    ext i; exact dM.repr_nabla_eq_ofMatrix b m i
  have hss0Dual : IsDiffSemisimple (DiffMod.ofMatrix D A).dual :=
    isDiffSemisimple_dual_ofMatrix D hconst A (isDiffSemisimple_of_diffEquiv e he hM)
  refine isDiffSemisimple_of_diffEquiv e.dualMap (fun α => ?_) hss0Dual
  ext m
  change D (α (e m)) - α ((DiffMod.ofMatrix D A).nabla (e m)) = D (α (e m)) - α (e (dM.nabla m))
  rw [he m]

end Dwork
