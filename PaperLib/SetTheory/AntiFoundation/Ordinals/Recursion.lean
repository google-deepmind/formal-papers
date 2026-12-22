module

public import PaperLib.SetTheory.AntiFoundation.Ordinals.TransitiveClosure

/-!
# Internal von Neumann Ordinals, Transfinite Induction, and Transfinite Recursion

This module develops internal von Neumann ordinals and internal transfinite induction and recursion
inside any first-order model `(V : Type u) [Language.set.Structure V]` of `zfcMinusTheory`
(without assuming the Axiom of Foundation):

1. **Internal von Neumann ordinals**: `IsOrdinal` (transitivity, strict linear ordering by `∈ₛ`,
   and minimal elements for nonempty internal subsets), `UniformFODef.isOrdinal`,
   `isOrdinal_emptySet`, `isOrdinal_omegaSet`, `IsOrdinal.notMem_self`, `IsOrdinal.mem_isOrdinal`,
   `isOrdinal_succSet`, `ordinal_trichotomy`, `isOrdinal_sUnionSet`,
   `exists_min_ordinal_of_FODef`, `exists_unique_min_ordinal_of_FODef`, and `ordinal_induction`.
2. **Function restrictions and domain predicate**: `IsFnOn`, `UniformFODef.isFnOn`, `restrictFn`,
   and `UniformFODef.eq_restrictFn`.
3. **Internal transfinite recursion**: `IsOrdRecApprox`, `exists_unique_ordRecApprox`,
   `ordRecApprox`, `ordRec`, `ordRec_spec`, `ordRec_eq_iff`, and
   `UniformFODef.isOrdinal_and_eq_ordRec`.

## Main declarations

* `FirstOrder.Language.IsOrdinal`, `isOrdinal_iff`, `UniformFODef.isOrdinal`.
* `FirstOrder.Language.isOrdinal_emptySet`, `isOrdinal_omegaSet`, `IsOrdinal.notMem_self`,
  `IsOrdinal.mem_isOrdinal`, `isOrdinal_succSet`, `ordinal_trichotomy`, `isOrdinal_sUnionSet`,
  `exists_min_ordinal_of_FODef`, `exists_unique_min_ordinal_of_FODef`, `ordinal_induction`.
* `FirstOrder.Language.IsFnOn`, `restrictFn`, `IsOrdRecApprox`, `exists_unique_ordRecApprox`,
  `ordRecApprox`, `ordRec`, `ordRec_spec`, `ordRec_eq_iff`, `UniformFODef.isOrdinal_and_eq_ordRec`.

## References

* Daheng Ju, *A new kind of anti-foundation axioms*, arXiv:2608.21682 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

universe u

open FirstOrder

namespace FirstOrder.Language

open Structure

/-! ### 1. Internal von Neumann ordinals and transfinite induction -/

section OrdinalDef

variable {V : Type u} [Language.set.Structure V]

/-- `α : V` is an *internal von Neumann ordinal* if `α` is transitive, strictly linearly ordered
by `∈ₛ` (irreflexive, transitive, trichotomous), and every nonempty internal subset `S ⊆ α` has an
`∈ₛ`-minimal element. -/
def IsOrdinal (α : V) : Prop :=
  IsTransitiveSet α ∧
    (∀ x : V, x ∈ₛ α → ¬ (x ∈ₛ x)) ∧
    (∀ x y z : V, x ∈ₛ α → y ∈ₛ α → z ∈ₛ α → x ∈ₛ y → y ∈ₛ z → x ∈ₛ z) ∧
    (∀ x y : V, x ∈ₛ α → y ∈ₛ α → x ∈ₛ y ∨ x = y ∨ y ∈ₛ x) ∧
    (∀ S : V, (∀ z : V, z ∈ₛ S → z ∈ₛ α) → (∃ z : V, z ∈ₛ S) →
      ∃ m : V, m ∈ₛ S ∧ ∀ z : V, z ∈ₛ S → ¬ (z ∈ₛ m))

/-- Characterization of `IsOrdinal`. -/
theorem isOrdinal_iff {α : V} :
    IsOrdinal α ↔
      IsTransitiveSet α ∧
        (∀ x : V, x ∈ₛ α → ¬ (x ∈ₛ x)) ∧
        (∀ x y z : V, x ∈ₛ α → y ∈ₛ α → z ∈ₛ α → x ∈ₛ y → y ∈ₛ z → x ∈ₛ z) ∧
        (∀ x y : V, x ∈ₛ α → y ∈ₛ α → x ∈ₛ y ∨ x = y ∨ y ∈ₛ x) ∧
        (∀ S : V, (∀ z : V, z ∈ₛ S → z ∈ₛ α) → (∃ z : V, z ∈ₛ S) →
          ∃ m : V, m ∈ₛ S ∧ ∀ z : V, z ∈ₛ S → ¬ (z ∈ₛ m)) :=
  Iff.rfl

/-- An internal ordinal does not belong to itself. -/
theorem IsOrdinal.notMem_self {α : V} (hα : IsOrdinal α) : ¬ (α ∈ₛ α) :=
  fun h ↦ hα.2.1 α h h

/-- Transitivity projection of `IsOrdinal`. -/
theorem IsOrdinal.isTransitiveSet {α : V} (hα : IsOrdinal α) : IsTransitiveSet α :=
  hα.1

/-- Every element of an internal ordinal is an internal ordinal. -/
theorem IsOrdinal.mem_isOrdinal {α β : V} (hα : IsOrdinal α) (hβ : β ∈ₛ α) : IsOrdinal β := by
  have hsub : ∀ x : V, x ∈ₛ β → x ∈ₛ α := fun x hx ↦ hα.1.mem_trans hβ hx
  refine (isOrdinal_iff).mpr ⟨(isTransitiveSet_iff).mpr fun y hy z hz ↦ ?_,
    fun x hx ↦ hα.2.1 x (hsub x hx),
    fun x y z hx hy hz hxy hyz ↦ hα.2.2.1 x y z (hsub x hx) (hsub y hy) (hsub z hz) hxy hyz,
    fun x y hx hy ↦ hα.2.2.2.1 x y (hsub x hx) (hsub y hy),
    fun S hS hne ↦ hα.2.2.2.2 S (fun z hz ↦ hsub z (hS z hz)) hne⟩
  exact hα.2.2.1 z y β (hα.1.mem_trans (hsub y hy) hz) (hsub y hy) hβ hz hy

end OrdinalDef

/-- `IsOrdinal (xs i)` is `UniformFODef` over `zfcMinusTheory`. -/
theorem UniformFODef.isOrdinal {n : ℕ} (i : Fin n) :
    UniformFODef (fun V _ (_ : V ⊨ zfcMinusTheory) (xs : Fin n → V) ↦ IsOrdinal (xs i)) := by
  have h1 : UniformFODef (fun V _ (_ : V ⊨ zfcMinusTheory) (xs : Fin n → V) ↦
      IsTransitiveSet (xs i)) :=
    UniformFODef.isTransitiveSet i
  have h2 : UniformFODef (fun V _ (_ : V ⊨ zfcMinusTheory) (xs : Fin n → V) ↦
      ∀ x : V, x ∈ₛ xs i → ¬ (x ∈ₛ x)) :=
    (UniformFODef.bdAll i (UniformFODef.of_mem (Fin.last n) (Fin.last n)).not).congr
      fun _ _ _ _ ↦ by simp only [Fin.snoc_last]
  have h3 : UniformFODef (fun V _ (_ : V ⊨ zfcMinusTheory) (xs : Fin n → V) ↦
      ∀ x y z : V, x ∈ₛ xs i → y ∈ₛ xs i → z ∈ₛ xs i → x ∈ₛ y → y ∈ₛ z → x ∈ₛ z) :=
    (UniformFODef.bdAll i (UniformFODef.bdAll i.castSucc (UniformFODef.bdAll i.castSucc.castSucc
      ((UniformFODef.of_mem (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc).imp
        ((UniformFODef.of_mem (Fin.last (n + 1)).castSucc (Fin.last (n + 2))).imp
          (UniformFODef.of_mem (Fin.last n).castSucc.castSucc (Fin.last (n + 2)))))))).congr
      fun _ _ _ _ ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact ⟨fun h x y z hx hy hz hxy hyz ↦ h x hx y hy z hz hxy hyz,
          fun h x hx y hy z hz hxy hyz ↦ h x y z hx hy hz hxy hyz⟩
  have h4 : UniformFODef (fun V _ (_ : V ⊨ zfcMinusTheory) (xs : Fin n → V) ↦
      ∀ x y : V, x ∈ₛ xs i → y ∈ₛ xs i → x ∈ₛ y ∨ x = y ∨ y ∈ₛ x) :=
    (UniformFODef.bdAll i (UniformFODef.bdAll i.castSucc
      ((UniformFODef.of_mem (Fin.last n).castSucc (Fin.last (n + 1))).or
        ((UniformFODef.of_eq (Fin.last n).castSucc (Fin.last (n + 1))).or
          (UniformFODef.of_mem (Fin.last (n + 1)) (Fin.last n).castSucc))))).congr
      fun _ _ _ _ ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact ⟨fun h x y hx hy ↦ h x hx y hy, fun h x hx y hy ↦ h x y hx hy⟩
  have h5 : UniformFODef (fun V _ hV (xs : Fin n → V) ↦
      ∀ S : V, S ∈ₛ powersetSet hV (xs i) → (∃ z : V, z ∈ₛ S) →
        ∃ m : V, m ∈ₛ S ∧ ∀ z : V, z ∈ₛ S → ¬ (z ∈ₛ m)) :=
    (UniformFODef.letUnique₁ (fun _ _ hV ys ↦ powersetSet hV (ys i))
      (UniformFODef.eq_powersetSet (Fin.last n) i.castSucc)
      (UniformFODef.bdAll (Fin.last n)
        ((UniformFODef.ex (UniformFODef.of_mem (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc)).imp
          (UniformFODef.bdEx (Fin.last (n + 1))
            (UniformFODef.bdAll (Fin.last (n + 1)).castSucc
              (UniformFODef.of_mem (Fin.last (n + 3)) (Fin.last (n + 2)).castSucc).not))))).congr
      fun _ _ _ _ ↦ by simp only [Fin.snoc_last, Fin.snoc_castSucc]
  refine (h1.and (h2.and (h3.and (h4.and h5)))).congr fun _ _ hV _ ↦ ?_
  rw [isOrdinal_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  exact ⟨fun h S hS ↦ h S ((setMem_powersetSet_iff hV).mpr hS),
    fun h S hS ↦ h S ((setMem_powersetSet_iff hV).mp hS)⟩

section OrdinalProps

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- `emptySet hV` is an internal ordinal. -/
@[simp]
theorem isOrdinal_emptySet : IsOrdinal (emptySet hV) :=
  (isOrdinal_iff).mpr ⟨isTransitiveSet_emptySet hV,
    fun x hx ↦ (not_setMem_emptySet hV x hx).elim,
    fun x _ _ hx ↦ (not_setMem_emptySet hV x hx).elim,
    fun x _ hx ↦ (not_setMem_emptySet hV x hx).elim,
    fun _ hS ⟨_, hz⟩ ↦ (not_setMem_emptySet hV _ (hS _ hz)).elim⟩

/-- `omegaSet hV` is an internal ordinal. -/
@[simp]
theorem isOrdinal_omegaSet : IsOrdinal (omegaSet hV) :=
  (isOrdinal_iff).mpr ⟨isTransitiveSet_omegaSet hV,
    fun _ hx ↦ mem_omegaSet_notMem_self hV hx,
    fun _ _ _ _ _ hz hxy hyz ↦ (mem_omegaSet_isTransitiveSet hV hz).mem_trans hyz hxy,
    fun _ _ hx hy ↦ mem_omegaSet_trichotomy hV hx hy,
    fun _ hS hne ↦ exists_min_omegaSet hV hS hne⟩

/-- The successor `succSet hV α` of an internal ordinal `α` is an internal ordinal. -/
theorem isOrdinal_succSet {α : V} (hα : IsOrdinal α) : IsOrdinal (succSet hV α) := by
  refine (isOrdinal_iff).mpr ⟨(isTransitiveSet_iff).mpr fun y hy z hz ↦ ?_,
    fun x hx ↦ ?_, fun x y z hx hy hz hxy hyz ↦ ?_, fun x y hx hy ↦ ?_, fun S hS hne ↦ ?_⟩
  · rcases (setMem_succSet_iff hV).mp hy with hyα | rfl
    · exact (setMem_succSet_iff hV).mpr (Or.inl (hα.1.mem_trans hyα hz))
    · exact (setMem_succSet_iff hV).mpr (Or.inl hz)
  · rcases (setMem_succSet_iff hV).mp hx with hxα | rfl
    · exact hα.2.1 x hxα
    · exact hα.notMem_self
  · rcases (setMem_succSet_iff hV).mp hz with hzα | rfl
    · have hyα : y ∈ₛ α := hα.1.mem_trans hzα hyz
      have hxα : x ∈ₛ α := hα.1.mem_trans hyα hxy
      exact hα.2.2.1 x y z hxα hyα hzα hxy hyz
    · exact hα.1.mem_trans hyz hxy
  · rcases (setMem_succSet_iff hV).mp hx with hxα | rfl <;>
      rcases (setMem_succSet_iff hV).mp hy with hyα | rfl
    · exact hα.2.2.2.1 x y hxα hyα
    · exact Or.inl hxα
    · exact Or.inr (Or.inr hyα)
    · exact Or.inr (Or.inl rfl)
  · by_cases hne' : ∃ w : V, w ∈ₛ interSet hV S α
    · obtain ⟨m, hm, hmin⟩ := hα.2.2.2.2 (interSet hV S α)
        (fun w hw ↦ ((setMem_interSet_iff hV).mp hw).2) hne'
      obtain ⟨hmS, hmα⟩ := (setMem_interSet_iff hV).mp hm
      refine ⟨m, hmS, fun z hzS hzm ↦ hmin z ?_ hzm⟩
      exact (setMem_interSet_iff hV).mpr ⟨hzS, hα.1.mem_trans hmα hzm⟩
    · obtain ⟨w, hwS⟩ := hne
      have hwα : ¬ (w ∈ₛ α) := fun h ↦ hne' ⟨w, (setMem_interSet_iff hV).mpr ⟨hwS, h⟩⟩
      have hw_eq : w = α := ((setMem_succSet_iff hV).mp (hS w hwS)).elim
        (fun h ↦ (hwα h).elim) fun h ↦ h
      refine ⟨α, hw_eq ▸ hwS, fun z hzS hzα ↦ ?_⟩
      exact hne' ⟨z, (setMem_interSet_iff hV).mpr ⟨hzS, hzα⟩⟩

private lemma ordinal_subset_eq_or_mem (hV : V ⊨ zfcMinusTheory) {α β : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hsub : ∀ x : V, x ∈ₛ α → x ∈ₛ β) :
    α = β ∨ α ∈ₛ β := by
  by_cases hne : ∃ x : V, x ∈ₛ sdiffSet hV β α
  · obtain ⟨m, hm, hmin⟩ := hβ.2.2.2.2 (sdiffSet hV β α)
      (fun z hz ↦ ((setMem_sdiffSet_iff hV).mp hz).1) hne
    obtain ⟨hmβ, hmα⟩ := (setMem_sdiffSet_iff hV).mp hm
    have hm_eq : m = α := ext_of_model hV fun ξ ↦ ⟨fun hξm ↦ by
      by_contra hξα
      exact hmin ξ ((setMem_sdiffSet_iff hV).mpr ⟨hβ.1.mem_trans hmβ hξm, hξα⟩) hξm,
      fun hξα ↦ by
        rcases hβ.2.2.2.1 ξ m (hsub ξ hξα) hmβ with hlt | rfl | hgt
        · exact hlt
        · exact (hmα hξα).elim
        · exact (hmα (hα.1.mem_trans hξα hgt)).elim⟩
    exact Or.inr (hm_eq ▸ hmβ)
  · left
    refine ext_of_model hV fun x ↦ ⟨hsub x, fun hxβ ↦ ?_⟩
    by_contra hxα
    exact hne ⟨x, (setMem_sdiffSet_iff hV).mpr ⟨hxβ, hxα⟩⟩

/-- Trichotomy of internal ordinals: `α ∈ₛ β ∨ α = β ∨ β ∈ₛ α`. -/
theorem ordinal_trichotomy (hV : V ⊨ zfcMinusTheory) {α β : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) :
    α ∈ₛ β ∨ α = β ∨ β ∈ₛ α := by
  let C := interSet hV α β
  have hC_sub_α : ∀ x : V, x ∈ₛ C → x ∈ₛ α := fun _ hx ↦ ((setMem_interSet_iff hV).mp hx).1
  have hC_sub_β : ∀ x : V, x ∈ₛ C → x ∈ₛ β := fun _ hx ↦ ((setMem_interSet_iff hV).mp hx).2
  have hC_ord : IsOrdinal C := by
    refine (isOrdinal_iff).mpr ⟨(isTransitiveSet_iff).mpr fun y hy z hz ↦ ?_,
      fun x hx ↦ hα.2.1 x (hC_sub_α x hx),
      fun x y z hx hy hz hxy hyz ↦
        hα.2.2.1 x y z (hC_sub_α x hx) (hC_sub_α y hy) (hC_sub_α z hz) hxy hyz,
      fun x y hx hy ↦ hα.2.2.2.1 x y (hC_sub_α x hx) (hC_sub_α y hy),
      fun S hS hne ↦ hα.2.2.2.2 S (fun z hz ↦ hC_sub_α z (hS z hz)) hne⟩
    exact (setMem_interSet_iff hV).mpr
      ⟨hα.1.mem_trans (hC_sub_α y hy) hz, hβ.1.mem_trans (hC_sub_β y hy) hz⟩
  rcases ordinal_subset_eq_or_mem hV hC_ord hα hC_sub_α with hCα | hCα <;>
    rcases ordinal_subset_eq_or_mem hV hC_ord hβ hC_sub_β with hCβ | hCβ
  · exact Or.inr (Or.inl (hCα.symm.trans hCβ))
  · exact Or.inl (hCα ▸ hCβ)
  · exact Or.inr (Or.inr (hCβ ▸ hCα))
  · exact (hC_ord.notMem_self ((setMem_interSet_iff hV).mpr ⟨hCα, hCβ⟩)).elim

/-- The union `sUnionSet hV s` of a set of internal ordinals is an internal ordinal. -/
theorem isOrdinal_sUnionSet (hV : V ⊨ zfcMinusTheory) {s : V}
    (hs : ∀ α : V, α ∈ₛ s → IsOrdinal α) : IsOrdinal (sUnionSet hV s) := by
  refine (isOrdinal_iff).mpr ⟨(isTransitiveSet_iff).mpr fun y hy z hz ↦ ?_,
    fun x hx ↦ ?_, fun x y z hx hy hz hxy hyz ↦ ?_, fun x y hx hy ↦ ?_, fun S hS hne ↦ ?_⟩
  · obtain ⟨α, hαs, hyα⟩ := (setMem_sUnionSet_iff hV).mp hy
    exact (setMem_sUnionSet_iff hV).mpr ⟨α, hαs, (hs α hαs).1.mem_trans hyα hz⟩
  · obtain ⟨α, hαs, hxα⟩ := (setMem_sUnionSet_iff hV).mp hx
    exact (hs α hαs).2.1 x hxα
  · obtain ⟨α, hαs, hzα⟩ := (setMem_sUnionSet_iff hV).mp hz
    have hα := hs α hαs
    have hyα : y ∈ₛ α := hα.1.mem_trans hzα hyz
    have hxα : x ∈ₛ α := hα.1.mem_trans hyα hxy
    exact hα.2.2.1 x y z hxα hyα hzα hxy hyz
  · obtain ⟨α, hαs, hxα⟩ := (setMem_sUnionSet_iff hV).mp hx
    obtain ⟨β, hβs, hyβ⟩ := (setMem_sUnionSet_iff hV).mp hy
    exact ordinal_trichotomy hV ((hs α hαs).mem_isOrdinal hxα) ((hs β hβs).mem_isOrdinal hyβ)
  · obtain ⟨a, haS⟩ := hne
    obtain ⟨α, hαs, haα⟩ := (setMem_sUnionSet_iff hV).mp (hS a haS)
    have hα := hs α hαs
    obtain ⟨m, hm, hmin⟩ := hα.2.2.2.2 (interSet hV S α)
      (fun w hw ↦ ((setMem_interSet_iff hV).mp hw).2)
      ⟨a, (setMem_interSet_iff hV).mpr ⟨haS, haα⟩⟩
    obtain ⟨hmS, hmα⟩ := (setMem_interSet_iff hV).mp hm
    refine ⟨m, hmS, fun z hzS hzm ↦ hmin z ?_ hzm⟩
    exact (setMem_interSet_iff hV).mpr ⟨hzS, hα.1.mem_trans hmα hzm⟩

/-- Least-ordinal principle for any `FODefOn` class of internal ordinals. -/
theorem exists_min_ordinal_of_FODef (hV : V ⊨ zfcMinusTheory) {n : ℕ}
    {P : (Fin (n + 1) → V) → Prop} (hP : FODefOn V P)
    (ps : Fin n → V) (hne : ∃ α : V, IsOrdinal α ∧ P (Fin.snoc ps α)) :
    ∃ μ : V, IsOrdinal μ ∧ P (Fin.snoc ps μ) ∧
      ∀ β : V, IsOrdinal β → P (Fin.snoc ps β) → ¬ (β ∈ₛ μ) := by
  obtain ⟨α₀, hα₀, hP₀⟩ := hne
  let Q : (Fin (n + 1) → V) → Prop := fun xs ↦ IsOrdinal (xs (Fin.last n)) ∧ P xs
  have hQ : FODefOn V Q :=
    ((UniformFODef.isOrdinal (Fin.last n)).foDefOn V hV).and hP
  let S := FODefOn.sepSet hV hQ ps (succSet hV α₀)
  have hα₀S : α₀ ∈ₛ S := by
    rw [FODefOn.setMem_sepSet_iff]
    refine ⟨(setMem_succSet_iff hV).mpr (Or.inr rfl), ?_⟩
    simp only [Q, Fin.snoc_last]
    exact ⟨hα₀, hP₀⟩
  obtain ⟨μ, hμS, hmin⟩ := (isOrdinal_succSet hV hα₀).2.2.2.2 S
    (fun z hz ↦ ((FODefOn.setMem_sepSet_iff (hV := hV)).mp hz).1) ⟨α₀, hα₀S⟩
  obtain ⟨hμ_sub, hμQ⟩ := (FODefOn.setMem_sepSet_iff (hV := hV)).mp hμS
  simp only [Q, Fin.snoc_last] at hμQ
  refine ⟨μ, hμQ.1, hμQ.2, fun β hβ hPβ hβμ ↦ hmin β ?_ hβμ⟩
  rw [FODefOn.setMem_sepSet_iff]
  refine ⟨(isOrdinal_succSet hV hα₀).1.mem_trans hμ_sub hβμ, ?_⟩
  simp only [Q, Fin.snoc_last]
  exact ⟨hβ, hPβ⟩

/-- Unique least-ordinal principle for any `FODefOn` class of internal ordinals. -/
theorem exists_unique_min_ordinal_of_FODef (hV : V ⊨ zfcMinusTheory) {n : ℕ}
    {P : (Fin (n + 1) → V) → Prop} (hP : FODefOn V P)
    (ps : Fin n → V) (hne : ∃ α : V, IsOrdinal α ∧ P (Fin.snoc ps α)) :
    ∃! μ : V, IsOrdinal μ ∧ P (Fin.snoc ps μ) ∧
      ∀ β : V, IsOrdinal β → P (Fin.snoc ps β) → ¬ (β ∈ₛ μ) := by
  obtain ⟨μ, hμ, hPμ, hmin⟩ := exists_min_ordinal_of_FODef hV hP ps hne
  refine ⟨μ, ⟨hμ, hPμ, hmin⟩, fun μ' ⟨hμ', hPμ', hmin'⟩ ↦ ?_⟩
  rcases ordinal_trichotomy hV hμ' hμ with hlt | heq | hgt
  · exact (hmin μ' hμ' hPμ' hlt).elim
  · exact heq
  · exact (hmin' μ hμ hPμ hgt).elim

/-- Internal transfinite induction on `IsOrdinal` for `FODefOn` predicates with parameters. -/
theorem ordinal_induction (hV : V ⊨ zfcMinusTheory) {n : ℕ}
    {P : (Fin (n + 1) → V) → Prop} (hP : FODefOn V P)
    (ps : Fin n → V)
    (hstep : ∀ α : V, IsOrdinal α → (∀ β : V, β ∈ₛ α → P (Fin.snoc ps β)) → P (Fin.snoc ps α)) :
    ∀ α : V, IsOrdinal α → P (Fin.snoc ps α) := by
  by_contra hfail
  push Not at hfail
  obtain ⟨μ, hμ, hnot, hmin⟩ := exists_min_ordinal_of_FODef hV hP.not ps hfail
  exact hnot (hstep μ hμ fun β hβμ ↦ by
    by_contra hnotβ
    exact hmin β (hμ.mem_isOrdinal hβμ) hnotβ hβμ)

end OrdinalProps

/-! ### 2. Function domain predicates and restrictions -/

section FnRestriction

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- `f` is an internal function with exact domain `a`. -/
def IsFnOn (f a : V) : Prop :=
  IsFn hV f ∧
    (∀ p : V, p ∈ₛ f → ∃ x y : V, x ∈ₛ a ∧ p = kuratowskiPair hV x y) ∧
    (∀ x : V, x ∈ₛ a → ∃ y : V, kuratowskiPair hV x y ∈ₛ f)

/-- Characterization of `IsFnOn`. -/
theorem isFnOn_iff {f a : V} :
    IsFnOn hV f a ↔
      IsFn hV f ∧
        (∀ p : V, p ∈ₛ f → ∃ x y : V, x ∈ₛ a ∧ p = kuratowskiPair hV x y) ∧
        (∀ x : V, x ∈ₛ a → ∃ y : V, kuratowskiPair hV x y ∈ₛ f) :=
  Iff.rfl

/-- Internal restriction of `h` to domain `a`, formed via Separation on `h`. -/
noncomputable def restrictFn (h a : V) : V :=
  let φ : Language.set.BoundedFormula Empty 3 :=
    (bmem (3 : Fin 5) 0 ⊓ isPairB 2 3 4).ex.ex
  sepFormulaSet hV φ ![a] h

/-- Membership characterization for `restrictFn hV h a`. -/
@[simp]
theorem setMem_restrictFn_iff {h a p : V} :
    p ∈ₛ restrictFn hV h a ↔
      p ∈ₛ h ∧ ∃ x y : V, x ∈ₛ a ∧ p = kuratowskiPair hV x y := by
  dsimp only [restrictFn]
  rw [setMem_sepFormulaSet_iff]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_bmem,
    realize_isPairB_iff_isKuratowskiPair, isKuratowskiPair_iff_eq hV]
  constructor
  · rintro ⟨hph, x, y, hx, heq⟩
    exact ⟨hph, x, y, hx, heq⟩
  · rintro ⟨hph, x, y, hx, heq⟩
    exact ⟨hph, x, y, hx, heq⟩

/-- Restriction to `emptySet hV` is `emptySet hV`. -/
@[simp]
theorem restrictFn_emptySet (h : V) : restrictFn hV h (emptySet hV) = emptySet hV :=
  ext_of_model hV fun p ↦ by
    simp only [setMem_restrictFn_iff, not_setMem_emptySet, false_and, exists_false, and_false]

end FnRestriction

/-- `IsFnOn hV (xs f) (xs a)` is `UniformFODef`. -/
theorem UniformFODef.isFnOn {n : ℕ} (f a : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsFnOn hV (xs f) (xs a)) :=
  have h2 : UniformFODef (fun V _ hV (xs : Fin n → V) ↦
      ∀ p : V, p ∈ₛ xs f → ∃ x y : V, x ∈ₛ xs a ∧ p = kuratowskiPair hV x y) :=
    (UniformFODef.bdAll f (UniformFODef.bdEx a.castSucc (UniformFODef.ex
      (UniformFODef.eq_kuratowskiPair (Fin.last n).castSucc.castSucc
        (Fin.last (n + 1)).castSucc (Fin.last (n + 2)))))).congr
      fun _ _ _ _ ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ exists_and_left.symm
  have h3 : UniformFODef (fun V _ hV (xs : Fin n → V) ↦
      ∀ x : V, x ∈ₛ xs a → ∃ y : V, kuratowskiPair hV x y ∈ₛ xs f) :=
    (UniformFODef.bdAll a (UniformFODef.ex
      (UniformFODef.mem_kuratowskiPair f.castSucc.castSucc
        (Fin.last n).castSucc (Fin.last (n + 1))))).congr
      fun _ _ _ _ ↦ by simp only [Fin.snoc_last, Fin.snoc_castSucc]
  ((UniformFODef.isFn f).and (h2.and h3)).congr fun _ _ hV _ ↦ (isFnOn_iff hV).symm

/-- `xs r = restrictFn hV (xs f) (xs a)` is `UniformFODef`. -/
theorem UniformFODef.eq_restrictFn {n : ℕ} (r f a : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs r = restrictFn hV (xs f) (xs a)) :=
  (UniformFODef.all ((UniformFODef.of_mem (Fin.last n) r.castSucc).iff
    ((UniformFODef.of_mem (Fin.last n) f.castSucc).and
      (UniformFODef.bdEx a.castSucc (UniformFODef.ex
        (UniformFODef.eq_kuratowskiPair (Fin.last n).castSucc.castSucc
          (Fin.last (n + 1)).castSucc (Fin.last (n + 2)))))))).congr fun _ _ hV _ ↦ by
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    refine ⟨fun h ↦ ext_of_model hV fun p ↦ (h p).trans ?_, fun h p ↦ ?_⟩
    · rw [setMem_restrictFn_iff]
      exact and_congr_right fun _ ↦ exists_congr fun _ ↦ exists_and_left.symm
    · rw [h, setMem_restrictFn_iff]
      exact and_congr_right fun _ ↦ exists_congr fun _ ↦ exists_and_left

/-! ### 3. Internal transfinite recursion along `IsOrdinal` -/

section OrdRec

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- An internal `α`-approximation `h` for transfinite recursion along a `(m + 3)`-ary relation `P`
with parameters `ps : Fin m → V`: `IsFnOn hV h α` and `P (ps, β, h|_β, h(β))` for all `β ∈ₛ α`. -/
def IsOrdRecApprox {m : ℕ} (P : (Fin (m + 3) → V) → Prop) (ps : Fin m → V)
    (α h : V) : Prop :=
  IsFnOn hV h α ∧
    ∀ β : V, β ∈ₛ α →
      P (Fin.snoc (Fin.snoc (Fin.snoc ps β) (restrictFn hV h β)) (fnApp hV h β))

/-- Characterization of `IsOrdRecApprox`. -/
theorem isOrdRecApprox_iff {m : ℕ} {P : (Fin (m + 3) → V) → Prop} {ps : Fin m → V} {α h : V} :
    IsOrdRecApprox hV P ps α h ↔
      IsFnOn hV h α ∧
        ∀ β : V, β ∈ₛ α →
          P (Fin.snoc (Fin.snoc (Fin.snoc ps β) (restrictFn hV h β)) (fnApp hV h β)) :=
  Iff.rfl

private lemma foDefOn_isOrdRecApprox {m : ℕ} {P : (Fin (m + 3) → V) → Prop} (hP : FODefOn V P) :
    FODefOn V (fun xs : Fin (m + 2) → V ↦
      IsOrdRecApprox hV P (fun i ↦ xs i.castSucc.castSucc)
        (xs (Fin.last m).castSucc) (xs (Fin.last (m + 1)))) := by
  let αi : Fin (m + 2) := (Fin.last m).castSucc
  let hi : Fin (m + 2) := Fin.last (m + 1)
  have h1 : FODefOn V (fun xs : Fin (m + 2) → V ↦ IsFnOn hV (xs hi) (xs αi)) :=
    (UniformFODef.isFnOn hi αi).foDefOn V hV
  have hP' : FODefOn V (fun ys : Fin (m + 5) → V ↦
      P (Fin.snoc (Fin.snoc (Fin.snoc (ys ∘
        fun i : Fin m ↦ i.castSucc.castSucc.castSucc.castSucc.castSucc)
        (ys (Fin.last (m + 2)).castSucc.castSucc))
        (ys (Fin.last (m + 3)).castSucc))
        (ys (Fin.last (m + 4))))) :=
    FODefOn.snoc₃ (k := 5) hP (Fin.last (m + 2)).castSucc.castSucc (Fin.last (m + 3)).castSucc
      (Fin.last (m + 4))
      (fun i ↦ i.castSucc.castSucc.castSucc.castSucc.castSucc)
  have h2 : FODefOn V (fun xs : Fin (m + 2) → V ↦
      ∀ β : V, β ∈ₛ xs αi → ∃ r y : V,
        r = restrictFn hV (xs hi) β ∧ kuratowskiPair hV β y ∈ₛ xs hi ∧
        P (Fin.snoc (Fin.snoc (Fin.snoc (fun i ↦ xs i.castSucc.castSucc) β) r) y)) :=
    (FODefOn.bdAll αi (FODefOn.ex (FODefOn.ex
      (((UniformFODef.eq_restrictFn (Fin.last (m + 3)).castSucc hi.castSucc.castSucc.castSucc
          (Fin.last (m + 2)).castSucc.castSucc).foDefOn V hV).and
        ((FODefOn.mem_kuratowskiPair hV hi.castSucc.castSucc.castSucc
          (Fin.last (m + 2)).castSucc.castSucc (Fin.last (m + 4))).and hP'))))).congr
      fun _ ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
          and_congr_right fun _ ↦ and_congr_right fun _ ↦ iff_of_eq (by
            congr 1; congr 1; congr 1; congr 1; funext i
            simp only [Function.comp_apply, Fin.snoc_castSucc])
  refine (h1.and h2).congr fun xs ↦ ?_
  rw [isOrdRecApprox_iff]
  refine and_congr_right fun hfn ↦ forall₂_congr fun β hβα ↦ ?_
  constructor
  · rintro ⟨r, y, rfl, hy, hP⟩
    rwa [fnApp_eq_of_mem hV hfn.1 hy]
  · intro hP
    obtain ⟨y, hy⟩ := hfn.2.2 β hβα
    exact ⟨restrictFn hV (xs hi) β, y, rfl, hy, (fnApp_eq_of_mem hV hfn.1 hy).symm ▸ hP⟩

private lemma isFnOn_restrictFn {h a b : V} (hf : IsFnOn hV h a)
    (hba : ∀ x : V, x ∈ₛ b → x ∈ₛ a) : IsFnOn hV (restrictFn hV h b) b := by
  refine (isFnOn_iff hV).mpr ⟨(isFn_iff hV).mpr ⟨fun p hp ↦ ?_, fun x y₁ y₂ h1 h2 ↦ ?_⟩,
    fun p hp ↦ ((setMem_restrictFn_iff hV).mp hp).2, fun x hx ↦ ?_⟩
  · obtain ⟨-, x, y, -, rfl⟩ := (setMem_restrictFn_iff hV).mp hp; exact ⟨x, y, rfl⟩
  · exact hf.1.2 x y₁ y₂ ((setMem_restrictFn_iff hV).mp h1).1 ((setMem_restrictFn_iff hV).mp h2).1
  · obtain ⟨y, hy⟩ := hf.2.2 x (hba x hx)
    exact ⟨y, (setMem_restrictFn_iff hV).mpr ⟨hy, x, y, hx, rfl⟩⟩

private lemma fnApp_restrictFn {h a b x : V} (hf : IsFnOn hV h a)
    (hba : ∀ z : V, z ∈ₛ b → z ∈ₛ a) (hx : x ∈ₛ b) :
    fnApp hV (restrictFn hV h b) x = fnApp hV h x := by
  obtain ⟨y, hy⟩ := hf.2.2 x (hba x hx)
  have hy' : kuratowskiPair hV x y ∈ₛ restrictFn hV h b :=
    (setMem_restrictFn_iff hV).mpr ⟨hy, x, y, hx, rfl⟩
  rw [fnApp_eq_of_mem hV hf.1 hy, fnApp_eq_of_mem hV (isFnOn_restrictFn hV hf hba).1 hy']

private lemma restrictFn_restrictFn {h b c : V} (hcb : ∀ z : V, z ∈ₛ c → z ∈ₛ b) :
    restrictFn hV (restrictFn hV h b) c = restrictFn hV h c := by
  refine ext_of_model hV fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨hp1, x, y, hxc, rfl⟩ := (setMem_restrictFn_iff hV).mp hp
    exact (setMem_restrictFn_iff hV).mpr ⟨((setMem_restrictFn_iff hV).mp hp1).1, x, y, hxc, rfl⟩
  · obtain ⟨hph, x, y, hxc, rfl⟩ := (setMem_restrictFn_iff hV).mp hp
    exact (setMem_restrictFn_iff hV).mpr
      ⟨(setMem_restrictFn_iff hV).mpr ⟨hph, x, y, hcb x hxc, rfl⟩, x, y, hxc, rfl⟩

private lemma isOrdRecApprox_restrict {m : ℕ} {P : (Fin (m + 3) → V) → Prop} {ps : Fin m → V}
    {α β h : V} (hα : IsOrdinal α) (hβα : β ∈ₛ α) (hh : IsOrdRecApprox hV P ps α h) :
    IsOrdRecApprox hV P ps β (restrictFn hV h β) := by
  have hsub : ∀ z : V, z ∈ₛ β → z ∈ₛ α := fun z hz ↦ hα.1.mem_trans hβα hz
  refine (isOrdRecApprox_iff hV).mpr ⟨isFnOn_restrictFn hV hh.1 hsub, fun γ hγβ ↦ ?_⟩
  have hsubγ : ∀ z : V, z ∈ₛ γ → z ∈ₛ β := fun z hz ↦ (hα.mem_isOrdinal hβα).1.mem_trans hγβ hz
  rw [restrictFn_restrictFn hV hsubγ, fnApp_restrictFn hV hh.1 hsub hγβ]
  exact hh.2 γ (hsub γ hγβ)

private lemma ordRecApprox_agree {m : ℕ} {P : (Fin (m + 3) → V) → Prop}
    {ps : Fin m → V}
    (hF : ∀ α g : V, IsOrdinal α → IsFnOn hV g α →
      ∃! z : V, P (Fin.snoc (Fin.snoc (Fin.snoc ps α) g) z))
    {α₁ α₂ h₁ h₂ : V} (hα₁ : IsOrdinal α₁) (hα₂ : IsOrdinal α₂)
    (hh₁ : IsOrdRecApprox hV P ps α₁ h₁) (hh₂ : IsOrdRecApprox hV P ps α₂ h₂) :
    ∀ β : V, β ∈ₛ α₁ → β ∈ₛ α₂ → fnApp hV h₁ β = fnApp hV h₂ β := by
  have hQ : FODefOn V (fun xs : Fin (m + 5) → V ↦
      xs (Fin.last (m + 4)) ∈ₛ xs (Fin.last m).castSucc.castSucc.castSucc.castSucc →
      xs (Fin.last (m + 4)) ∈ₛ xs (Fin.last (m + 1)).castSucc.castSucc.castSucc →
      ∀ y₁ y₂ : V,
        kuratowskiPair hV (xs (Fin.last (m + 4))) y₁ ∈ₛ xs (Fin.last (m + 2)).castSucc.castSucc →
        kuratowskiPair hV (xs (Fin.last (m + 4))) y₂ ∈ₛ xs (Fin.last (m + 3)).castSucc →
        y₁ = y₂) :=
    ((FODefOn.of_mem (Fin.last (m + 4)) (Fin.last m).castSucc.castSucc.castSucc.castSucc).imp
      ((FODefOn.of_mem (Fin.last (m + 4)) (Fin.last (m + 1)).castSucc.castSucc.castSucc).imp
        (FODefOn.all (FODefOn.all
          ((FODefOn.mem_kuratowskiPair hV
              (Fin.last (m + 2)).castSucc.castSucc.castSucc.castSucc
              (Fin.last (m + 4)).castSucc.castSucc (Fin.last (m + 5)).castSucc).imp
            ((FODefOn.mem_kuratowskiPair hV (Fin.last (m + 3)).castSucc.castSucc.castSucc
              (Fin.last (m + 4)).castSucc.castSucc (Fin.last (m + 6))).imp
              (FODefOn.of_eq (Fin.last (m + 5)).castSucc (Fin.last (m + 6))))))))).congr
      fun _ ↦ by simp only [Fin.snoc_last, Fin.snoc_castSucc]
  have h := ordinal_induction hV hQ (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ps α₁) α₂) h₁) h₂)
    (fun β hβ ih hβα₁ hβα₂ y₁ y₂ hy₁ hy₂ ↦ by
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at ih hβα₁ hβα₂ hy₁ hy₂
      have hrest : restrictFn hV h₁ β = restrictFn hV h₂ β := by
        refine ext_of_model hV fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
        · obtain ⟨hph, γ, u, hγβ, rfl⟩ := (setMem_restrictFn_iff hV).mp hp
          have hγα₁ : γ ∈ₛ α₁ := hα₁.1.mem_trans hβα₁ hγβ
          have hγα₂ : γ ∈ₛ α₂ := hα₂.1.mem_trans hβα₂ hγβ
          obtain ⟨v, hv⟩ := hh₂.1.2.2 γ hγα₂
          have huv : u = v := ih γ hγβ hγα₁ hγα₂ u v hph hv
          exact (setMem_restrictFn_iff hV).mpr ⟨huv ▸ hv, γ, u, hγβ, rfl⟩
        · obtain ⟨hph, γ, u, hγβ, rfl⟩ := (setMem_restrictFn_iff hV).mp hp
          have hγα₁ : γ ∈ₛ α₁ := hα₁.1.mem_trans hβα₁ hγβ
          have hγα₂ : γ ∈ₛ α₂ := hα₂.1.mem_trans hβα₂ hγβ
          obtain ⟨v, hv⟩ := hh₁.1.2.2 γ hγα₁
          have huv : v = u := ih γ hγβ hγα₁ hγα₂ v u hv hph
          exact (setMem_restrictFn_iff hV).mpr ⟨huv ▸ hv, γ, u, hγβ, rfl⟩
      have hrf₁ := isFnOn_restrictFn hV hh₁.1 fun z hz ↦ hα₁.1.mem_trans hβα₁ hz
      have hy₁_eq : y₁ = fnApp hV h₁ β := (fnApp_eq_of_mem hV hh₁.1.1 hy₁).symm
      have hy₂_eq : y₂ = fnApp hV h₂ β := (fnApp_eq_of_mem hV hh₂.1.1 hy₂).symm
      rw [hy₁_eq, hy₂_eq]
      exact (hF β (restrictFn hV h₁ β) hβ hrf₁).unique
        (hh₁.2 β hβα₁) (hrest ▸ hh₂.2 β hβα₂))
  intro β hβα₁ hβα₂
  have hβ := hα₁.mem_isOrdinal hβα₁
  obtain ⟨y₁, hy₁⟩ := hh₁.1.2.2 β hβα₁
  obtain ⟨y₂, hy₂⟩ := hh₂.1.2.2 β hβα₂
  have h' := h β hβ
  simp only [Fin.snoc_last, Fin.snoc_castSucc] at h'
  rw [fnApp_eq_of_mem hV hh₁.1.1 hy₁, fnApp_eq_of_mem hV hh₂.1.1 hy₂]
  exact h' hβα₁ hβα₂ y₁ y₂ hy₁ hy₂

private lemma ordRecApprox_ext {m : ℕ} {P : (Fin (m + 3) → V) → Prop}
    {ps : Fin m → V}
    (hF : ∀ α g : V, IsOrdinal α → IsFnOn hV g α →
      ∃! z : V, P (Fin.snoc (Fin.snoc (Fin.snoc ps α) g) z))
    {α h₁ h₂ : V} (hα : IsOrdinal α)
    (hh₁ : IsOrdRecApprox hV P ps α h₁) (hh₂ : IsOrdRecApprox hV P ps α h₂) : h₁ = h₂ := by
  refine ext_of_model hV fun p ↦ ⟨fun hp₁ ↦ ?_, fun hp₂ ↦ ?_⟩
  · obtain ⟨β, y₁, hβα, rfl⟩ := hh₁.1.2.1 p hp₁
    obtain ⟨y₂, hy₂⟩ := hh₂.1.2.2 β hβα
    have heq := ordRecApprox_agree hV hF hα hα hh₁ hh₂ β hβα hβα
    rw [fnApp_eq_of_mem hV hh₁.1.1 hp₁, fnApp_eq_of_mem hV hh₂.1.1 hy₂] at heq
    exact heq ▸ hy₂
  · obtain ⟨β, y₂, hβα, rfl⟩ := hh₂.1.2.1 p hp₂
    obtain ⟨y₁, hy₁⟩ := hh₁.1.2.2 β hβα
    have heq := ordRecApprox_agree hV hF hα hα hh₁ hh₂ β hβα hβα
    rw [fnApp_eq_of_mem hV hh₁.1.1 hy₁, fnApp_eq_of_mem hV hh₂.1.1 hp₂] at heq
    exact heq ▸ hy₁

/-- Every internal ordinal `α` admits a unique `α`-approximation `h` for internal transfinite
recursion along `P`. -/
theorem exists_unique_ordRecApprox {m : ℕ} {P : (Fin (m + 3) → V) → Prop} (hP : FODefOn V P)
    (ps : Fin m → V)
    (hF : ∀ α g : V, IsOrdinal α → IsFnOn hV g α →
      ∃! z : V, P (Fin.snoc (Fin.snoc (Fin.snoc ps α) g) z)) :
    ∀ α : V, IsOrdinal α → ∃! h : V, IsOrdRecApprox hV P ps α h := by
  have hQ : FODefOn V (fun xs : Fin (m + 1) → V ↦
      ∃ h : V, IsOrdRecApprox hV P (fun i ↦ xs i.castSucc) (xs (Fin.last m)) h) :=
    (foDefOn_isOrdRecApprox hV hP).ex.congr fun _ ↦
      exists_congr fun _ ↦ iff_of_eq (by simp only [Fin.snoc_last, Fin.snoc_castSucc])
  have hex := ordinal_induction hV hQ ps fun α hα ih ↦ by
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at ih ⊢
    have hPstep : FODefOn V (fun xs : Fin (m + 2) → V ↦
        ∃ hβ y : V, IsOrdRecApprox hV P (fun i ↦ xs i.castSucc.castSucc)
          (xs (Fin.last m).castSucc) hβ ∧
          P (Fin.snoc (Fin.snoc (Fin.snoc (fun i ↦ xs i.castSucc.castSucc)
            (xs (Fin.last m).castSucc)) hβ) y) ∧
          xs (Fin.last (m + 1)) = kuratowskiPair hV (xs (Fin.last m).castSucc) y) := by
      have hP' : FODefOn V (fun ys : Fin (m + 4) → V ↦
          P (Fin.snoc (Fin.snoc (Fin.snoc (ys ∘
            fun i : Fin m ↦ i.castSucc.castSucc.castSucc.castSucc)
            (ys (Fin.last m).castSucc.castSucc.castSucc))
            (ys (Fin.last (m + 2)).castSucc))
            (ys (Fin.last (m + 3))))) :=
        FODefOn.snoc₃ (k := 4) hP (Fin.last m).castSucc.castSucc.castSucc
          (Fin.last (m + 2)).castSucc (Fin.last (m + 3))
          (fun i ↦ i.castSucc.castSucc.castSucc.castSucc)
      have hApp : FODefOn V (fun ys : Fin (m + 4) → V ↦
          IsOrdRecApprox hV P (fun i ↦ ys i.castSucc.castSucc.castSucc.castSucc)
            (ys (Fin.last m).castSucc.castSucc.castSucc) (ys (Fin.last (m + 2)).castSucc)) :=
        (FODefOn.relabel (Fin.snoc (Fin.snoc (fun i : Fin m ↦
          i.castSucc.castSucc.castSucc.castSucc)
          (Fin.last m).castSucc.castSucc.castSucc)
          (Fin.last (m + 2)).castSucc) (foDefOn_isOrdRecApprox hV hP)).congr fun ys ↦ by
          simp only [Function.comp_apply, Fin.snoc_last, Fin.snoc_castSucc]
      exact (FODefOn.ex (FODefOn.ex (hApp.and (hP'.and
        (FODefOn.eq_kuratowskiPair hV (Fin.last (m + 1)).castSucc.castSucc
          (Fin.last m).castSucc.castSucc.castSucc (Fin.last (m + 3))))))).congr fun _ ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
          and_congr_left fun _ ↦ iff_of_eq (by
            congr 1; congr 1; congr 1; congr 1; funext i
            simp only [Function.comp_apply, Fin.snoc_castSucc])
    have huniq_step : ∀ β : V, β ∈ₛ α → ∀ p₁ p₂ : V,
        (∃ hβ y : V, IsOrdRecApprox hV P ps β hβ ∧
          P (Fin.snoc (Fin.snoc (Fin.snoc ps β) hβ) y) ∧ p₁ = kuratowskiPair hV β y) →
        (∃ hβ y : V, IsOrdRecApprox hV P ps β hβ ∧
          P (Fin.snoc (Fin.snoc (Fin.snoc ps β) hβ) y) ∧ p₂ = kuratowskiPair hV β y) →
        p₁ = p₂ := by
      rintro β hβα p₁ p₂ ⟨hb₁, y₁, hhb₁, hPy₁, rfl⟩ ⟨hb₂, y₂, hhb₂, hPy₂, rfl⟩
      have hβ := hα.mem_isOrdinal hβα
      have hbeq : hb₁ = hb₂ := ordRecApprox_ext hV hF hβ hhb₁ hhb₂
      rw [← hbeq] at hPy₂
      exact congrArg (kuratowskiPair hV β) ((hF β hb₁ hβ hhb₁.1).unique hPy₁ hPy₂)
    let h := FODefOn.imageSet hV hPstep ps α (fun β hβα p₁ p₂ h1 h2 ↦ by
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at h1 h2
      exact huniq_step β hβα p₁ p₂ h1 h2)
    have hh_mem : ∀ p : V, p ∈ₛ h ↔ ∃ β : V, β ∈ₛ α ∧
        ∃ hβ y : V, IsOrdRecApprox hV P ps β hβ ∧
          P (Fin.snoc (Fin.snoc (Fin.snoc ps β) hβ) y) ∧ p = kuratowskiPair hV β y := fun p ↦ by
      rw [FODefOn.setMem_imageSet_iff]
      refine exists_congr fun β ↦ and_congr_right fun _ ↦ ?_
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
    have hh_fnOn : IsFnOn hV h α := by
      refine (isFnOn_iff hV).mpr ⟨(isFn_iff hV).mpr ⟨fun p hp ↦ ?_, fun β y₁ y₂ h1 h2 ↦ ?_⟩,
        fun p hp ↦ ?_, fun β hβα ↦ ?_⟩
      · obtain ⟨β, -, -, y, -, -, heq⟩ := (hh_mem p).mp hp; exact ⟨β, y, heq⟩
      · obtain ⟨β₁, hβ₁α, hb₁, y₁', hhb₁, hPy₁, heq₁⟩ := (hh_mem _).mp h1
        obtain ⟨β₂, -, hb₂, y₂', hhb₂, hPy₂, heq₂⟩ := (hh_mem _).mp h2
        obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq₁
        obtain ⟨hβeq, rfl⟩ := (kuratowskiPair_inj hV).mp heq₂
        subst hβeq
        have hβ := hα.mem_isOrdinal hβ₁α
        have hbeq : hb₁ = hb₂ := ordRecApprox_ext hV hF hβ hhb₁ hhb₂
        exact (hF β hb₁ hβ hhb₁.1).unique hPy₁ (hbeq ▸ hPy₂)
      · obtain ⟨β, hβα, -, y, -, -, heq⟩ := (hh_mem p).mp hp; exact ⟨β, y, hβα, heq⟩
      · obtain ⟨hβ, hhβ⟩ := ih β hβα
        obtain ⟨y, hPy, -⟩ := hF β hβ (hα.mem_isOrdinal hβα) hhβ.1
        exact ⟨y, (hh_mem _).mpr ⟨β, hβα, hβ, y, hhβ, hPy, rfl⟩⟩
    refine ⟨h, hh_fnOn, fun β hβα ↦ ?_⟩
    obtain ⟨hβ, hhβ⟩ := ih β hβα
    obtain ⟨y, hPy, -⟩ := hF β hβ (hα.mem_isOrdinal hβα) hhβ.1
    have hmem : kuratowskiPair hV β y ∈ₛ h := (hh_mem _).mpr ⟨β, hβα, hβ, y, hhβ, hPy, rfl⟩
    have hrest : restrictFn hV h β = hβ := by
      refine ext_of_model hV fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
      · obtain ⟨hph, γ, u, hγβ, rfl⟩ := (setMem_restrictFn_iff hV).mp hp
        obtain ⟨γ', -, hγ', u', hhγ', hPu', heq⟩ := (hh_mem _).mp hph
        obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq
        obtain ⟨v, hv⟩ := hhβ.1.2.2 γ hγβ
        have hγ_ord := (hα.mem_isOrdinal hβα).mem_isOrdinal hγβ
        have hrest_eq : restrictFn hV hβ γ = hγ' := ordRecApprox_ext hV hF hγ_ord
          (isOrdRecApprox_restrict hV (hα.mem_isOrdinal hβα) hγβ hhβ) hhγ'
        have hu_eq : fnApp hV hβ γ = u :=
          (hF γ hγ' hγ_ord hhγ'.1).unique (hrest_eq ▸ hhβ.2 γ hγβ) hPu'
        rwa [← fnApp_eq_of_mem hV hhβ.1.1 hv, hu_eq] at hv
      · obtain ⟨γ, u, hγβ, rfl⟩ := hhβ.1.2.1 p hp
        have hγα : γ ∈ₛ α := hα.1.mem_trans hβα hγβ
        have hγ_ord := hα.mem_isOrdinal hγα
        obtain ⟨hγ, hhγ⟩ := ih γ hγα
        obtain ⟨v, hPv, -⟩ := hF γ hγ hγ_ord hhγ.1
        have hrest_γ : restrictFn hV hβ γ = hγ := ordRecApprox_ext hV hF hγ_ord
          (isOrdRecApprox_restrict hV (hα.mem_isOrdinal hβα) hγβ hhβ) hhγ
        have hu_eq : u = v := (hF γ hγ hγ_ord hhγ.1).unique
          (hrest_γ ▸ (fnApp_eq_of_mem hV hhβ.1.1 hp) ▸ hhβ.2 γ hγβ) hPv
        exact (setMem_restrictFn_iff hV).mpr
          ⟨(hh_mem _).mpr ⟨γ, hγα, hγ, v, hhγ, hPv, hu_eq ▸ rfl⟩, γ, u, hγβ, rfl⟩
    rw [fnApp_eq_of_mem hV hh_fnOn.1 hmem, hrest]
    exact hPy
  intro α hα
  obtain ⟨h, hh⟩ := by simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hex α hα
  exact ⟨h, hh, fun h' hh' ↦ ordRecApprox_ext hV hF hα hh' hh⟩

/-- The unique `α`-approximation for internal transfinite recursion along `P`. -/
noncomputable def ordRecApprox {m : ℕ} (P : (Fin (m + 3) → V) → Prop) (ps : Fin m → V)
    (α : V) : V :=
  @dite V (∃! h : V, IsOrdRecApprox hV P ps α h) (Classical.propDecidable _)
    (fun hh ↦ Classical.choose hh.exists) (fun _ ↦ emptySet hV)

/-- Internal transfinite-recursion class value at `α` along `P`. -/
noncomputable def ordRec {m : ℕ} (P : (Fin (m + 3) → V) → Prop) (ps : Fin m → V) (α : V) : V :=
  @dite V (∃! h : V, IsOrdRecApprox hV P ps α h) (Classical.propDecidable _)
    (fun hh ↦ @dite V (∃ y : V, P (Fin.snoc (Fin.snoc (Fin.snoc ps α)
        (Classical.choose hh.exists)) y)) (Classical.propDecidable _)
      (fun hy ↦ Classical.choose hy) (fun _ ↦ emptySet hV))
    (fun _ ↦ emptySet hV)

private lemma ordRecApprox_spec_of_ex {m : ℕ} {P : (Fin (m + 3) → V) → Prop} (hP : FODefOn V P)
    (ps : Fin m → V)
    (hF : ∀ α g : V, IsOrdinal α → IsFnOn hV g α →
      ∃! z : V, P (Fin.snoc (Fin.snoc (Fin.snoc ps α) g) z))
    {α : V} (hα : IsOrdinal α) :
    IsOrdRecApprox hV P ps α (ordRecApprox hV P ps α) ∧
      P (Fin.snoc (Fin.snoc (Fin.snoc ps α) (ordRecApprox hV P ps α)) (ordRec hV P ps α)) := by
  have hex := exists_unique_ordRecApprox hV hP ps hF α hα
  have happ : ordRecApprox hV P ps α = Classical.choose hex.exists := by
    rw [ordRecApprox, dite_eq_left_of_eq_true (eq_true hex)]
  have hch : IsOrdRecApprox hV P ps α (ordRecApprox hV P ps α) :=
    happ ▸ Classical.choose_spec hex.exists
  have hPex : ∃ y : V, P (Fin.snoc (Fin.snoc (Fin.snoc ps α) (ordRecApprox hV P ps α)) y) :=
    (hF α _ hα hch.1).exists
  have hPex' : ∃ y : V,
      P (Fin.snoc (Fin.snoc (Fin.snoc ps α) (Classical.choose hex.exists)) y) :=
    happ ▸ hPex
  have hrec : ordRec hV P ps α = Classical.choose hPex := by
    rw [ordRec, dite_eq_left_of_eq_true (eq_true hex), dite_eq_left_of_eq_true (eq_true hPex')]
    exact (hF α (Classical.choose hex.exists) hα (Classical.choose_spec hex.exists).1).unique
      (Classical.choose_spec (of_eq_true (eq_true hPex'))) (happ ▸ Classical.choose_spec hPex)
  exact ⟨hch, by rw [hrec]; exact Classical.choose_spec hPex⟩

/-- Specification of `ordRecApprox` and `ordRec`: for every ordinal `α`, `ordRecApprox` is the
unique `α`-approximation, `P (ps, α, ordRecApprox hV P ps α, ordRec hV P ps α)` holds, and
`ordRecApprox` agrees with `ordRec` on all `β ∈ₛ α`. -/
theorem ordRec_spec {m : ℕ} {P : (Fin (m + 3) → V) → Prop} (hP : FODefOn V P)
    (ps : Fin m → V)
    (hF : ∀ α g : V, IsOrdinal α → IsFnOn hV g α →
      ∃! z : V, P (Fin.snoc (Fin.snoc (Fin.snoc ps α) g) z))
    {α : V} (hα : IsOrdinal α) :
    IsOrdRecApprox hV P ps α (ordRecApprox hV P ps α) ∧
      P (Fin.snoc (Fin.snoc (Fin.snoc ps α) (ordRecApprox hV P ps α)) (ordRec hV P ps α)) ∧
      ∀ β : V, β ∈ₛ α → fnApp hV (ordRecApprox hV P ps α) β = ordRec hV P ps β := by
  obtain ⟨hch, hval⟩ := ordRecApprox_spec_of_ex hV hP ps hF hα
  refine ⟨hch, hval, fun β hβα ↦ ?_⟩
  have hβ := hα.mem_isOrdinal hβα
  obtain ⟨hchβ, hvalβ⟩ := ordRecApprox_spec_of_ex hV hP ps hF hβ
  have hrest : IsOrdRecApprox hV P ps β (restrictFn hV (ordRecApprox hV P ps α) β) :=
    isOrdRecApprox_restrict hV hα hβα hch
  have hβ_eq : restrictFn hV (ordRecApprox hV P ps α) β = ordRecApprox hV P ps β :=
    (exists_unique_ordRecApprox hV hP ps hF β hβ).unique hrest hchβ
  have hPβ : P (Fin.snoc (Fin.snoc (Fin.snoc ps β) (ordRecApprox hV P ps β))
      (fnApp hV (ordRecApprox hV P ps α) β)) := by
    rw [← hβ_eq]
    exact hch.2 β hβα
  exact (hF β (ordRecApprox hV P ps β) hβ hchβ.1).unique hPβ hvalβ

/-- Uniqueness characterization of `ordRec hV P ps α` on internal ordinals. -/
theorem ordRec_eq_iff {m : ℕ} {P : (Fin (m + 3) → V) → Prop} (hP : FODefOn V P)
    (ps : Fin m → V)
    (hF : ∀ α g : V, IsOrdinal α → IsFnOn hV g α →
      ∃! z : V, P (Fin.snoc (Fin.snoc (Fin.snoc ps α) g) z))
    {α y : V} (hα : IsOrdinal α) :
    y = ordRec hV P ps α ↔
      ∃ h : V, IsOrdRecApprox hV P ps α h ∧ P (Fin.snoc (Fin.snoc (Fin.snoc ps α) h) y) := by
  have hspec := ordRec_spec hV hP ps hF hα
  constructor
  · rintro rfl
    exact ⟨ordRecApprox hV P ps α, hspec.1, hspec.2.1⟩
  · rintro ⟨h, hh, hPy⟩
    have heq : h = ordRecApprox hV P ps α :=
      (exists_unique_ordRecApprox hV hP ps hF α hα).unique hh hspec.1
    rw [heq] at hPy
    exact (hF α (ordRecApprox hV P ps α) hα hspec.1.1).unique hPy hspec.2.1

end OrdRec

/-- Uniform first-order definability of `IsOrdinal (xs a) ∧ xs t = ordRec hV ... (xs a)` for any
`UniformFODef` step relation `P`. -/
theorem UniformFODef.isOrdinal_and_eq_ordRec {n m : ℕ}
    (P : ∀ (V : Type u) [Language.set.Structure V], (V ⊨ zfcMinusTheory) →
      (Fin (m + 3) → V) → Prop)
    (hP : UniformFODef P)
    (hF : ∀ (V : Type u) [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
      (ps : Fin m → V) (α g : V), IsOrdinal α → IsFnOn hV g α →
      ∃! z : V, P V hV (Fin.snoc (Fin.snoc (Fin.snoc ps α) g) z))
    (g : Fin m → Fin n) (t a : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦
      IsOrdinal (xs a) ∧ xs t = ordRec hV (P V hV) (fun i ↦ xs (g i)) (xs a)) := by
  have hP' : UniformFODef (fun V _ hV (ys : Fin (n + 1) → V) ↦
      P V hV (Fin.snoc (Fin.snoc (Fin.snoc (fun i ↦ ys (g i).castSucc) (ys a.castSucc))
        (ys (Fin.last n))) (ys t.castSucc))) :=
    (UniformFODef.relabel (Fin.snoc (Fin.snoc (Fin.snoc (fun i ↦ (g i).castSucc) a.castSucc)
      (Fin.last n)) t.castSucc) hP).congr fun _ _ _ ys ↦ iff_of_eq (congrArg (P _ _) (funext fun i ↦
      Fin.lastCases (by simp) (fun j ↦ Fin.lastCases (by simp) (fun r ↦ Fin.lastCases (by simp)
        (fun q ↦ by simp [Fin.snoc_castSucc]) r) j) i))
  have hApprox : UniformFODef (fun V _ hV (ys : Fin (n + 1) → V) ↦
      IsOrdRecApprox hV (P V hV) (fun i ↦ ys (g i).castSucc)
        (ys a.castSucc) (ys (Fin.last n))) := by
    have h1 : UniformFODef (fun V _ hV (ys : Fin (n + 1) → V) ↦
        IsFnOn hV (ys (Fin.last n)) (ys a.castSucc)) :=
      UniformFODef.isFnOn (Fin.last n) a.castSucc
    have hP2 : UniformFODef (fun V _ hV (zs : Fin (n + 4) → V) ↦
        P V hV (Fin.snoc (Fin.snoc (Fin.snoc (fun i ↦ zs (g i).castSucc.castSucc.castSucc.castSucc)
          (zs (Fin.last (n + 1)).castSucc.castSucc))
          (zs (Fin.last (n + 2)).castSucc))
          (zs (Fin.last (n + 3))))) :=
      (UniformFODef.relabel (Fin.snoc (Fin.snoc (Fin.snoc
        (fun i ↦ (g i).castSucc.castSucc.castSucc.castSucc)
        (Fin.last (n + 1)).castSucc.castSucc) (Fin.last (n + 2)).castSucc) (Fin.last (n + 3)))
        hP).congr fun _ _ _ zs ↦ iff_of_eq (congrArg (P _ _) (funext fun i ↦
        Fin.lastCases (by simp) (fun j ↦ Fin.lastCases (by simp) (fun r ↦ Fin.lastCases (by simp)
          (fun q ↦ by simp [Fin.snoc_castSucc]) r) j) i))
    have h2 : UniformFODef (fun V _ hV (ys : Fin (n + 1) → V) ↦
        ∀ β : V, β ∈ₛ ys a.castSucc → ∃ r y : V,
          r = restrictFn hV (ys (Fin.last n)) β ∧ kuratowskiPair hV β y ∈ₛ ys (Fin.last n) ∧
          P V hV (Fin.snoc (Fin.snoc (Fin.snoc (fun i ↦ ys (g i).castSucc) β) r) y)) :=
      (UniformFODef.bdAll a.castSucc (UniformFODef.ex (UniformFODef.ex
        ((UniformFODef.eq_restrictFn (Fin.last (n + 2)).castSucc
            (Fin.last n).castSucc.castSucc.castSucc (Fin.last (n + 1)).castSucc.castSucc).and
          ((UniformFODef.mem_kuratowskiPair (Fin.last n).castSucc.castSucc.castSucc
            (Fin.last (n + 1)).castSucc.castSucc (Fin.last (n + 3))).and hP2))))).congr
        fun _ _ _ _ ↦ by simp only [Fin.snoc_last, Fin.snoc_castSucc]
    refine (h1.and h2).congr fun _ _ hV ys ↦ ?_
    rw [isOrdRecApprox_iff]
    refine and_congr_right fun hfn ↦ forall₂_congr fun β hβα ↦ ?_
    constructor
    · rintro ⟨r, y, rfl, hy, hPy⟩
      rwa [fnApp_eq_of_mem hV hfn.1 hy]
    · intro hPy
      obtain ⟨y, hy⟩ := hfn.2.2 β hβα
      exact ⟨restrictFn hV (ys (Fin.last n)) β, y, rfl, hy,
        (fnApp_eq_of_mem hV hfn.1 hy).symm ▸ hPy⟩
  exact ((UniformFODef.isOrdinal a).and ((hApprox.and hP').ex)).congr fun V _ hV xs ↦ by
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    exact and_congr_right fun hα ↦
      (ordRec_eq_iff hV (hP.foDefOn V hV) (fun i ↦ xs (g i))
        (hF V hV (fun i ↦ xs (g i))) hα).symm

end FirstOrder.Language
