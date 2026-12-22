module

public import PaperLib.Algebra.Module.BaerInjective

import PaperLib.RingTheory.Semisimple.Homological
import TauCeti.Algebra.Module.Injective.Basic
import TauCeti.Algebra.Module.Injective.Envelope.Existence

/-!
# Relative Injectivity, Pseudo-Injective Modules, Jain–Singh's Theorem, and Left `QI`-Rings

Over an associative unital ring `R` in universe `u`, this module develops the classical module- and
ring-theoretic hierarchy surrounding relative injectivity, pseudo-injectivity, and left `QI`-rings:

1. **Azumaya–Harada relative injectivity (`Module.IsRelInjective`)**: `M`-injectivity of a left
   `R`-module `E` via extension along submodule inclusions (`LinearMap.IsRelInjective`), equivalence
   with extension along arbitrary `R`-linear monomorphisms into `M`
   (`Module.isRelInjective_iff_forall_injective`), identification of self-relative injectivity with
   quasi-injectivity (`Module.isQuasiInjective_iff_isRelInjective_self`), permanence under
   monomorphisms/retracts/summands/`LinearEquiv`, and the **Azumaya–Harada finite direct-sum
   theorem** (`Module.isRelInjective_prod_right_iff`, `Module.isRelInjective_prod_left_iff`) with
   corollaries on finite powers `Fin n → M` and direct products of quasi-injective modules
   (`Module.isQuasiInjective_prod_iff`, `Module.IsQuasiInjective.prod_self`,
   `Module.IsQuasiInjective.pi_fin`).
2. **Pseudo-injective modules (`Module.IsPseudoInjective`) and Jain–Singh's theorem**: extension of
   submodule monomorphisms to endomorphisms, general monomorphism lifting
   (`Module.isPseudoInjective_iff_forall_injective`), left invertibility of injective endomorphisms
   (`Module.IsPseudoInjective.exists_leftInverse_of_injective`), permanence under retracts, direct
   summands, and binary product factors, graph-monomorphism descent from `M × E` to
   `Module.IsRelInjective R M E` (`Module.IsPseudoInjective.isRelInjective_of_prod`),
   **Jain–Singh's square and finite-power characterizations of quasi-injectivity**
   (`Module.isQuasiInjective_iff_isPseudoInjective_prod`,
   `Module.isQuasiInjective_iff_isPseudoInjective_pi`), and concrete witnesses over `ℤ`
   (`Module.isPseudoInjective_int_zmod_four`, `Module.not_isPseudoInjective_int_prod_int`).
3. **Left `QI`-rings (`Ring.IsQIRing`)**: Boyle's rings over which every quasi-injective left module
   is injective, Osofsky semisimple instance (`IsSemisimpleRing.instIsQIRing`), `RingEquiv`
   invariance (`RingEquiv.isQIRing_iff`), quasi-injectivity of fully invariant submodules of
   injective modules (`Submodule.IsFullyInvariant.isQuasiInjective_of_injective`), the three-way
   characterization (`Ring.isQIRing_tfae`) via binary products of quasi-injective modules and
   complementation of fully invariant submodules of injective modules (using the Johnson–Wong
   theorem), and concrete witnesses on `ℚ` and `ℤ` (`Ring.isQIRing_rat`, `Ring.not_isQIRing_int`).

## Main declarations

- `Module.IsRelInjective`, `Module.isRelInjective_iff_forall_injective`,
  `Module.isQuasiInjective_iff_isRelInjective_self`, `Module.Injective.instIsRelInjective`,
  `LinearEquiv.isRelInjective_left_iff`, `LinearEquiv.isRelInjective_right_iff`,
  `Module.isRelInjective_prod_right_iff`, `Module.isRelInjective_prod_left_iff`,
  `Module.IsRelInjective.pi_fin_left`, `Module.IsRelInjective.pi_fin_right`,
  `Module.isQuasiInjective_prod_iff`, `Module.IsQuasiInjective.prod_self`,
  `Module.IsQuasiInjective.pi_fin`.
- `Module.IsPseudoInjective`, `Module.isPseudoInjective_iff_forall_injective`,
  `Module.IsQuasiInjective.instIsPseudoInjective`, `LinearEquiv.isPseudoInjective_iff`,
  `Module.IsPseudoInjective.of_leftInverse`, `Module.IsPseudoInjective.of_isCompl`,
  `Module.IsPseudoInjective.prod_left`, `Module.IsPseudoInjective.prod_right`,
  `Module.IsPseudoInjective.exists_leftInverse_of_injective`,
  `Module.IsPseudoInjective.isRelInjective_of_prod`,
  `Module.isQuasiInjective_iff_isPseudoInjective_prod`,
  `Module.isQuasiInjective_iff_isPseudoInjective_pi`,
  `Module.isPseudoInjective_int_zmod_four`, `Module.not_isPseudoInjective_int_prod_int`.
- `Ring.IsQIRing`, `IsSemisimpleRing.instIsQIRing`, `RingEquiv.isQIRing_iff`,
  `Submodule.IsFullyInvariant.isQuasiInjective_of_injective`,
  `Ring.isQIRing_iff_forall_isQuasiInjective_prod`,
  `Ring.isQIRing_iff_forall_isFullyInvariant_exists_isCompl`,
  `Ring.forall_isQuasiInjective_prod_iff_forall_isFullyInvariant_exists_isCompl`,
  `Ring.isQIRing_tfae`, `Ring.isQIRing_rat`, `Ring.not_isQIRing_int`.

## References

* Mohammad Adarbeh, Mohammad Saleh, *Uniformly S-pseudo-injective modules*, arXiv:2509.05843
  (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

universe u

/-! ### 1. Azumaya–Harada relative injectivity and finite direct sums -/

section RelInjectiveBasic

/-- A left `R`-module `E` is **relatively injective** with respect to `M` (or **`M`-injective**,
after Azumaya) if for every submodule `K : Submodule R M`, the canonical inclusion
`K.subtype : K →ₗ[R] M` is `E`-injective (`LinearMap.IsRelInjective`). -/
class Module.IsRelInjective (R : Type u) [Ring R] (M E : Type u)
    [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E] : Prop where
  /-- Every submodule inclusion into `M` is relatively injective with respect to `E`. -/
  isRelInjective_subtype : ∀ K : Submodule R M, K.subtype.IsRelInjective E

variable {R : Type u} [Ring R] {M E : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]

/-- Characterization of `Module.IsRelInjective` via relative injectivity of submodule inclusions. -/
@[grind =]
theorem Module.isRelInjective_iff :
    Module.IsRelInjective R M E ↔ ∀ K : Submodule R M, K.subtype.IsRelInjective E :=
  ⟨fun h ↦ h.isRelInjective_subtype, fun h ↦ ⟨h⟩⟩

variable (R M E) in
/-- Definitional expansion of `Module.IsRelInjective`. -/
theorem Module.isRelInjective_def :
    Module.IsRelInjective R M E = (∀ K : Submodule R M, K.subtype.IsRelInjective E) :=
  propext Module.isRelInjective_iff

/-- A left `R`-module `E` is `M`-injective if and only if every injective `R`-linear map
`f : K →ₗ[R] M` (for `K : Type u`) is `E`-injective. -/
theorem Module.isRelInjective_iff_forall_injective :
    Module.IsRelInjective R M E ↔
      ∀ ⦃K : Type u⦄ [AddCommGroup K] [Module R K] (f : K →ₗ[R] M),
        Function.Injective f → f.IsRelInjective E := by
  rw [Module.isRelInjective_iff]
  refine ⟨fun h K _ _ f hf ↦ (LinearMap.isRelInjective_iff _ _).mpr fun g ↦ ?_,
    fun h K ↦ h K.subtype K.injective_subtype⟩
  let e : K ≃ₗ[R] LinearMap.range f := LinearEquiv.ofInjective f hf
  obtain ⟨φ, hφ⟩ := (LinearMap.isRelInjective_iff _ _).mp (h (LinearMap.range f))
    (g ∘ₗ e.symm.toLinearMap)
  exact ⟨φ, LinearMap.ext fun k ↦ by simpa [e] using LinearMap.congr_fun hφ (e k)⟩

/-- A left `R`-module `M` is quasi-injective if and only if `M` is relatively injective with
respect to itself. -/
theorem Module.isQuasiInjective_iff_isRelInjective_self :
    Module.IsQuasiInjective R M ↔ Module.IsRelInjective R M M := by
  rw [Module.isQuasiInjective_iff, Module.isRelInjective_iff]

/-- Every injective left `R`-module `E` is relatively injective with respect to every left
`R`-module `M` in the same universe. -/
instance Module.Injective.instIsRelInjective [Module.Injective R E] :
    Module.IsRelInjective R M E where
  isRelInjective_subtype K := Module.Injective.isRelInjective K.injective_subtype

/-- Every left `R`-module `E` is relatively injective with respect to a subsingleton module `M`. -/
instance Module.instIsRelInjectiveOfSubsingletonLeft [Subsingleton M] :
    Module.IsRelInjective R M E where
  isRelInjective_subtype K := (LinearMap.isRelInjective_iff _ _).mpr fun g ↦
    ⟨0, LinearMap.ext fun k ↦ by
      obtain rfl : k = 0 := Subsingleton.elim k 0
      simp⟩

/-- A subsingleton left `R`-module `E` is relatively injective with respect to every left
`R`-module `M`. -/
instance Module.instIsRelInjectiveOfSubsingletonRight [Subsingleton E] :
    Module.IsRelInjective R M E where
  isRelInjective_subtype K := (LinearMap.isRelInjective_iff K.subtype E).mpr fun g ↦
    ⟨0, LinearMap.ext fun k ↦ Subsingleton.elim _ (g k)⟩

end RelInjectiveBasic

section RelInjectivePermanence
variable {R : Type u} [Ring R] {M N E F : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

/-- Submodule permanence in the first variable: if `E` is `M`-injective and `s : N →ₗ[R] M` is
injective, then `E` is `N`-injective. -/
theorem Module.IsRelInjective.of_injective_left [Module.IsRelInjective R M E]
    {s : N →ₗ[R] M} (hs : Function.Injective s) : Module.IsRelInjective R N E := by
  rw [Module.isRelInjective_iff_forall_injective]
  intro K _ _ f hf
  rw [LinearMap.isRelInjective_iff]
  intro g
  obtain ⟨h, hh⟩ := (LinearMap.isRelInjective_iff _ _).mp
    ((Module.isRelInjective_iff_forall_injective.mp ‹_›) (s ∘ₗ f) (hs.comp hf)) g
  exact ⟨h ∘ₗ s, by rwa [LinearMap.comp_assoc]⟩

/-- Retract inheritance in the first variable: if `E` is `M`-injective and `N` is a linear retract
of `M`, then `E` is `N`-injective. -/
theorem Module.IsRelInjective.of_leftInverse_left [Module.IsRelInjective R M E]
    (s : N →ₗ[R] M) (r : M →ₗ[R] N) (hrs : ∀ x : N, r (s x) = x) :
    Module.IsRelInjective R N E :=
  Module.IsRelInjective.of_injective_left (Function.LeftInverse.injective hrs)

/-- Retract inheritance in the second variable: if `E` is `M`-injective and `F` is a linear retract
of `E`, then `F` is `M`-injective. -/
theorem Module.IsRelInjective.of_leftInverse_right [Module.IsRelInjective R M E]
    (s : F →ₗ[R] E) (r : E →ₗ[R] F) (hrs : ∀ y : F, r (s y) = y) :
    Module.IsRelInjective R M F where
  isRelInjective_subtype K := (LinearMap.isRelInjective_iff _ _).mpr fun g ↦ by
    obtain ⟨h, hh⟩ := (LinearMap.isRelInjective_iff _ _).mp
      (Module.IsRelInjective.isRelInjective_subtype (M := M) K) (s ∘ₗ g)
    exact ⟨r ∘ₗ h, LinearMap.ext fun k ↦ by
      simpa [hrs] using congrArg r (LinearMap.congr_fun hh k)⟩

/-- `R`-linear equivalences preserve relative injectivity in the first variable. -/
theorem Module.IsRelInjective.of_linearEquiv_left [Module.IsRelInjective R M E] (e : M ≃ₗ[R] N) :
    Module.IsRelInjective R N E :=
  Module.IsRelInjective.of_injective_left e.symm.injective

/-- `R`-linear equivalences preserve relative injectivity in the second variable. -/
theorem Module.IsRelInjective.of_linearEquiv_right [Module.IsRelInjective R M E] (e : E ≃ₗ[R] F) :
    Module.IsRelInjective R M F :=
  Module.IsRelInjective.of_leftInverse_right e.symm.toLinearMap e.toLinearMap e.apply_symm_apply

/-- An `R`-linear equivalence in the first variable preserves and reflects
`Module.IsRelInjective`. -/
theorem LinearEquiv.isRelInjective_left_iff (e : M ≃ₗ[R] N) :
    Module.IsRelInjective R M E ↔ Module.IsRelInjective R N E :=
  ⟨fun h ↦ @Module.IsRelInjective.of_linearEquiv_left R _ M N E _ _ _ _ _ _ h e,
    fun h ↦ @Module.IsRelInjective.of_linearEquiv_left R _ N M E _ _ _ _ _ _ h e.symm⟩

/-- An `R`-linear equivalence in the second variable preserves and reflects
`Module.IsRelInjective`. -/
theorem LinearEquiv.isRelInjective_right_iff (e : E ≃ₗ[R] F) :
    Module.IsRelInjective R M E ↔ Module.IsRelInjective R M F :=
  ⟨fun h ↦ @Module.IsRelInjective.of_linearEquiv_right R _ M E F _ _ _ _ _ _ h e,
    fun h ↦ @Module.IsRelInjective.of_linearEquiv_right R _ M F E _ _ _ _ _ _ h e.symm⟩

/-- Simultaneous `R`-linear equivalences in both variables preserve and reflect
`Module.IsRelInjective`. -/
theorem LinearEquiv.isRelInjective_congr (e₁ : M ≃ₗ[R] N) (e₂ : E ≃ₗ[R] F) :
    Module.IsRelInjective R M E ↔ Module.IsRelInjective R N F :=
  (e₁.isRelInjective_left_iff).trans e₂.isRelInjective_right_iff

/-- Direct-summand inheritance in the first variable of `Module.IsRelInjective`. -/
theorem Module.IsRelInjective.of_isCompl_left [Module.IsRelInjective R M E]
    {D K : Submodule R M} (hDK : IsCompl D K) : Module.IsRelInjective R D E :=
  Module.IsRelInjective.of_leftInverse_left D.subtype (D.projectionOnto K hDK)
    (Submodule.projectionOnto_apply_left hDK)

/-- Direct-summand inheritance in the second variable of `Module.IsRelInjective`. -/
theorem Module.IsRelInjective.of_isCompl_right [Module.IsRelInjective R M E]
    {D K : Submodule R E} (hDK : IsCompl D K) : Module.IsRelInjective R M D :=
  Module.IsRelInjective.of_leftInverse_right D.subtype (D.projectionOnto K hDK)
    (Submodule.projectionOnto_apply_left hDK)

end RelInjectivePermanence

section AzumayaHaradaDirectSums
variable {R : Type u} [Ring R] {M M₁ M₂ E E₁ E₂ : Type u}
  [AddCommGroup M] [Module R M]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup E] [Module R E]
  [AddCommGroup E₁] [Module R E₁] [AddCommGroup E₂] [Module R E₂]

/-- Decomposition of `(Fin (n + 1) → M)` into `M × (Fin n → M)` as left `R`-modules. -/
private def finSuccLinearEquiv (n : ℕ) : (Fin (n + 1) → M) ≃ₗ[R] M × (Fin n → M) where
  toFun f := (f 0, fun i ↦ f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := Fin.cons_self_tail f
  right_inv p := by ext i <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Binary direct-product decomposition in the target of `Module.IsRelInjective`: `E₁ × E₂` is
`M`-injective if and only if both `E₁` and `E₂` are `M`-injective. -/
@[simp]
theorem Module.isRelInjective_prod_right_iff :
    Module.IsRelInjective R M (E₁ × E₂) ↔
      Module.IsRelInjective R M E₁ ∧ Module.IsRelInjective R M E₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun K ↦ (LinearMap.isRelInjective_iff K.subtype _).mpr fun g ↦ ?_⟩⟩
  · let _ := h
    exact Module.IsRelInjective.of_leftInverse_right
      (LinearMap.inl R E₁ E₂) (LinearMap.fst R E₁ E₂) fun _ ↦ rfl
  · let _ := h
    exact Module.IsRelInjective.of_leftInverse_right
      (LinearMap.inr R E₁ E₂) (LinearMap.snd R E₁ E₂) fun _ ↦ rfl
  · obtain ⟨φ₁, hφ₁⟩ := (LinearMap.isRelInjective_iff _ _).mp (h₁.isRelInjective_subtype K)
      ((LinearMap.fst R E₁ E₂) ∘ₗ g)
    obtain ⟨φ₂, hφ₂⟩ := (LinearMap.isRelInjective_iff _ _).mp (h₂.isRelInjective_subtype K)
      ((LinearMap.snd R E₁ E₂) ∘ₗ g)
    refine ⟨φ₁.prod φ₂, LinearMap.ext fun k ↦ Prod.ext ?_ ?_⟩
    · exact LinearMap.congr_fun hφ₁ k
    · exact LinearMap.congr_fun hφ₂ k

/-- **Azumaya–Harada theorem**: a left `R`-module `E` is `(M₁ × M₂)`-injective if and only if `E`
is both `M₁`-injective and `M₂`-injective. -/
@[simp]
theorem Module.isRelInjective_prod_left_iff :
    Module.IsRelInjective R (M₁ × M₂) E ↔
      Module.IsRelInjective R M₁ E ∧ Module.IsRelInjective R M₂ E := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun K ↦ (LinearMap.isRelInjective_iff K.subtype E).mpr fun f ↦ ?_⟩⟩
  · let _ := h
    exact Module.IsRelInjective.of_injective_left
      (LinearMap.inl_injective (R := R) (M := M₁) (M₂ := M₂))
  · let _ := h
    exact Module.IsRelInjective.of_injective_left
      (LinearMap.inr_injective (R := R) (M := M₁) (M₂ := M₂))
  · let K₁ : Submodule R M₁ := K.comap (LinearMap.inl R M₁ M₂)
    let j₁ : K₁ →ₗ[R] K :=
      ((LinearMap.inl R M₁ M₂) ∘ₗ K₁.subtype).codRestrict K fun x ↦ x.property
    obtain ⟨g₁, hg₁⟩ := (LinearMap.isRelInjective_iff _ _).mp (h₁.isRelInjective_subtype K₁)
      (f ∘ₗ j₁)
    let δ : K →ₗ[R] E := f - g₁ ∘ₗ (LinearMap.fst R M₁ M₂) ∘ₗ K.subtype
    let K₂ : Submodule R M₂ := K.map (LinearMap.snd R M₁ M₂)
    let π : K →ₗ[R] K₂ :=
      ((LinearMap.snd R M₁ M₂) ∘ₗ K.subtype).codRestrict K₂ fun x ↦ ⟨x.val, x.property, rfl⟩
    have hπ_surj : Function.Surjective π := by
      rintro ⟨m₂, ⟨p, hpK, rfl⟩⟩
      exact ⟨⟨p, hpK⟩, rfl⟩
    have hker : LinearMap.ker π ≤ LinearMap.ker δ := by
      intro x hx
      have hx2 : x.val.2 = 0 := congrArg Subtype.val hx
      have hx1_mem : x.val.1 ∈ K₁ := by
        change (x.val.1, (0 : M₂)) ∈ K
        exact (Prod.ext rfl hx2.symm : (x.val.1, (0 : M₂)) = x.val) ▸ x.property
      have hj₁ : j₁ ⟨x.val.1, hx1_mem⟩ = x := Subtype.ext (Prod.ext rfl hx2.symm)
      have hg₁_eq : g₁ x.val.1 = f x :=
        (LinearMap.congr_fun hg₁ ⟨x.val.1, hx1_mem⟩).trans (congrArg f hj₁)
      rw [LinearMap.mem_ker]
      exact sub_eq_zero.mpr hg₁_eq.symm
    let eπ : (K ⧸ LinearMap.ker π) ≃ₗ[R] K₂ := π.quotKerEquivOfSurjective hπ_surj
    let α₂ : K₂ →ₗ[R] E := ((LinearMap.ker π).liftQ δ hker) ∘ₗ eπ.symm.toLinearMap
    obtain ⟨g₂, hg₂⟩ := (LinearMap.isRelInjective_iff _ _).mp (h₂.isRelInjective_subtype K₂) α₂
    refine ⟨g₁.coprod g₂, LinearMap.ext fun x ↦ ?_⟩
    have hπ_symm : eπ.symm (π x) = Submodule.Quotient.mk x :=
      eπ.injective (by simp [eπ])
    have hg₂_eq : g₂ x.val.2 = δ x := by
      calc
        g₂ x.val.2 = (g₂ ∘ₗ K₂.subtype) (π x) := rfl
        _ = α₂ (π x) := LinearMap.congr_fun hg₂ (π x)
        _ = (LinearMap.ker π).liftQ δ hker (eπ.symm (π x)) := rfl
        _ = δ x := by rw [hπ_symm, Submodule.liftQ_apply]
    change g₁ x.val.1 + g₂ x.val.2 = f x
    rw [hg₂_eq]
    exact add_sub_cancel (g₁ x.val.1) (f x)

/-- Finite-power Azumaya–Harada permanence in the first variable: if `E` is `M`-injective, then `E`
is `(Fin n → M)`-injective for every `n : ℕ`. -/
theorem Module.IsRelInjective.pi_fin_left (n : ℕ) (h : Module.IsRelInjective R M E) :
    Module.IsRelInjective R (Fin n → M) E := by
  induction n with
  | zero => exact inferInstance
  | succ n ih =>
    exact ((finSuccLinearEquiv (R := R) (M := M) n).isRelInjective_left_iff).mpr
      (Module.isRelInjective_prod_left_iff.mpr ⟨h, ih⟩)

/-- Finite-power permanence in the second variable: if `E` is `M`-injective, then `Fin n → E` is
`M`-injective for every `n : ℕ`. -/
theorem Module.IsRelInjective.pi_fin_right (n : ℕ) (h : Module.IsRelInjective R M E) :
    Module.IsRelInjective R M (Fin n → E) := by
  induction n with
  | zero => exact inferInstance
  | succ n ih =>
    exact ((finSuccLinearEquiv (R := R) (M := E) n).isRelInjective_right_iff).mpr
      (Module.isRelInjective_prod_right_iff.mpr ⟨h, ih⟩)

/-- **Harada's direct-sum characterization of quasi-injectivity**: a binary product `M₁ × M₂` of
left `R`-modules is quasi-injective if and only if `M₁` and `M₂` are quasi-injective and mutually
relatively injective (`Module.IsRelInjective R M₁ M₂` and `Module.IsRelInjective R M₂ M₁`). -/
theorem Module.isQuasiInjective_prod_iff :
    Module.IsQuasiInjective R (M₁ × M₂) ↔
      Module.IsQuasiInjective R M₁ ∧ Module.IsQuasiInjective R M₂ ∧
        Module.IsRelInjective R M₁ M₂ ∧ Module.IsRelInjective R M₂ M₁ := by
  rw [Module.isQuasiInjective_iff_isRelInjective_self, Module.isRelInjective_prod_right_iff,
    Module.isRelInjective_prod_left_iff, Module.isRelInjective_prod_left_iff,
    ← Module.isQuasiInjective_iff_isRelInjective_self,
    ← Module.isQuasiInjective_iff_isRelInjective_self]
  tauto

/-- If `M` is a quasi-injective left `R`-module, then `M × M` is quasi-injective. -/
theorem Module.IsQuasiInjective.prod_self (h : Module.IsQuasiInjective R M) :
    Module.IsQuasiInjective R (M × M) := by
  have hrel : Module.IsRelInjective R M M :=
    Module.isQuasiInjective_iff_isRelInjective_self.mp h
  exact Module.isQuasiInjective_prod_iff.mpr ⟨h, h, hrel, hrel⟩

/-- If `M` is a quasi-injective left `R`-module, then every finite power `Fin n → M` is
quasi-injective. -/
theorem Module.IsQuasiInjective.pi_fin (n : ℕ) (h : Module.IsQuasiInjective R M) :
    Module.IsQuasiInjective R (Fin n → M) :=
  Module.isQuasiInjective_iff_isRelInjective_self.mpr
    (((Module.isQuasiInjective_iff_isRelInjective_self.mp h).pi_fin_left n).pi_fin_right n)

end AzumayaHaradaDirectSums

/-! ### 2. Pseudo-injective modules and Jain–Singh's theorem -/

section PseudoInjectiveBasic

/-- A left `R`-module `E` is **pseudo-injective** (Jain–Singh, 1967) if every injective `R`-linear
map `f : K →ₗ[R] E` from a submodule `K : Submodule R E` into `E` extends to an `R`-linear
endomorphism `g : Module.End R E` satisfying `g ∘ₗ K.subtype = f`. -/
class Module.IsPseudoInjective (R : Type u) [Ring R] (E : Type u)
    [AddCommGroup E] [Module R E] : Prop where
  /-- Every monomorphism from a submodule of `E` into `E` extends to an endomorphism of `E`. -/
  exists_end_comp_subtype_eq :
    ∀ (K : Submodule R E) (f : K →ₗ[R] E),
      Function.Injective f → ∃ g : Module.End R E, g ∘ₗ K.subtype = f

variable {R : Type u} [Ring R] {E F : Type u}
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

/-- Characterization of `Module.IsPseudoInjective` via endomorphism extension of submodule
monomorphisms. -/
@[grind =]
theorem Module.isPseudoInjective_iff :
    Module.IsPseudoInjective R E ↔
      ∀ (K : Submodule R E) (f : K →ₗ[R] E),
        Function.Injective f → ∃ g : Module.End R E, g ∘ₗ K.subtype = f :=
  ⟨fun h ↦ h.exists_end_comp_subtype_eq, fun h ↦ ⟨h⟩⟩

variable (R E) in
/-- Definitional expansion of `Module.IsPseudoInjective`. -/
theorem Module.isPseudoInjective_def :
    Module.IsPseudoInjective R E =
      (∀ (K : Submodule R E) (f : K →ₗ[R] E),
        Function.Injective f → ∃ g : Module.End R E, g ∘ₗ K.subtype = f) :=
  propext Module.isPseudoInjective_iff

/-- A left `R`-module `E` is pseudo-injective if and only if for every pair of injective `R`-linear
maps `u, f : K →ₗ[R] E` (for `K : Type u`), there exists `g : Module.End R E` satisfying
`g ∘ₗ u = f`. -/
theorem Module.isPseudoInjective_iff_forall_injective :
    Module.IsPseudoInjective R E ↔
      ∀ ⦃K : Type u⦄ [AddCommGroup K] [Module R K] (u f : K →ₗ[R] E),
        Function.Injective u → Function.Injective f → ∃ g : Module.End R E, g ∘ₗ u = f := by
  rw [Module.isPseudoInjective_iff]
  refine ⟨fun h K _ _ u f hu hf ↦ ?_,
    fun h K f hf ↦ h K.subtype f K.injective_subtype hf⟩
  let e : K ≃ₗ[R] LinearMap.range u := LinearEquiv.ofInjective u hu
  obtain ⟨g, hg⟩ := h (LinearMap.range u) (f ∘ₗ e.symm.toLinearMap) (hf.comp e.symm.injective)
  exact ⟨g, LinearMap.ext fun k ↦ by simpa [e] using LinearMap.congr_fun hg (e k)⟩

/-- Every quasi-injective left `R`-module is pseudo-injective (and hence every injective left
`R`-module is pseudo-injective). -/
instance Module.IsQuasiInjective.instIsPseudoInjective [Module.IsQuasiInjective R E] :
    Module.IsPseudoInjective R E where
  exists_end_comp_subtype_eq K f :=
    Function.const _
      ((LinearMap.isRelInjective_iff _ _).mp (Module.IsQuasiInjective.isRelInjective_subtype K) f)

/-- Every linear retract of a pseudo-injective left `R`-module is pseudo-injective. -/
theorem Module.IsPseudoInjective.of_leftInverse [Module.IsPseudoInjective R E]
    (s : F →ₗ[R] E) (r : E →ₗ[R] F) (hrs : ∀ x : F, r (s x) = x) :
    Module.IsPseudoInjective R F := by
  have hs_inj : Function.Injective s := Function.LeftInverse.injective hrs
  rw [Module.isPseudoInjective_iff_forall_injective]
  intro K _ _ u f hu hf
  obtain ⟨g, hg⟩ := (Module.isPseudoInjective_iff_forall_injective.mp ‹_›)
    (s ∘ₗ u) (s ∘ₗ f) (hs_inj.comp hu) (hs_inj.comp hf)
  exact ⟨r ∘ₗ g ∘ₗ s, LinearMap.ext fun k ↦ by
    simpa [hrs] using congrArg r (LinearMap.congr_fun hg k)⟩

/-- Pseudo-injectivity is preserved across `R`-linear equivalences. -/
theorem Module.IsPseudoInjective.of_linearEquiv [Module.IsPseudoInjective R E] (e : E ≃ₗ[R] F) :
    Module.IsPseudoInjective R F :=
  Module.IsPseudoInjective.of_leftInverse e.symm.toLinearMap e.toLinearMap e.apply_symm_apply

/-- An `R`-linear equivalence preserves and reflects `Module.IsPseudoInjective`. -/
theorem LinearEquiv.isPseudoInjective_iff (e : E ≃ₗ[R] F) :
    Module.IsPseudoInjective R E ↔ Module.IsPseudoInjective R F :=
  ⟨fun h ↦ @Module.IsPseudoInjective.of_linearEquiv R _ E F _ _ _ _ h e,
    fun h ↦ @Module.IsPseudoInjective.of_linearEquiv R _ F E _ _ _ _ h e.symm⟩

/-- Every direct summand of a pseudo-injective left `R`-module is pseudo-injective. -/
theorem Module.IsPseudoInjective.of_isCompl [Module.IsPseudoInjective R E]
    {D K : Submodule R E} (hDK : IsCompl D K) : Module.IsPseudoInjective R D :=
  Module.IsPseudoInjective.of_leftInverse D.subtype (D.projectionOnto K hDK)
    (Submodule.projectionOnto_apply_left hDK)

/-- If a binary product `E × F` is pseudo-injective, then its first factor `E` is
pseudo-injective. -/
theorem Module.IsPseudoInjective.prod_left (h : Module.IsPseudoInjective R (E × F)) :
    Module.IsPseudoInjective R E :=
  @Module.IsPseudoInjective.of_leftInverse R _ (E × F) E _ _ _ _ h
    (LinearMap.inl R E F) (LinearMap.fst R E F) fun _ ↦ rfl

/-- If a binary product `E × F` is pseudo-injective, then its second factor `F` is
pseudo-injective. -/
theorem Module.IsPseudoInjective.prod_right (h : Module.IsPseudoInjective R (E × F)) :
    Module.IsPseudoInjective R F :=
  @Module.IsPseudoInjective.of_leftInverse R _ (E × F) F _ _ _ _ h
    (LinearMap.inr R E F) (LinearMap.snd R E F) fun _ ↦ rfl

/-- Every injective `R`-linear endomorphism `f : E →ₗ[R] E` of a pseudo-injective module `E` admits
a left inverse `g : Module.End R E` satisfying `g ∘ₗ f = LinearMap.id`. -/
theorem Module.IsPseudoInjective.exists_leftInverse_of_injective [Module.IsPseudoInjective R E]
    {f : E →ₗ[R] E} (hf : Function.Injective f) :
    ∃ g : Module.End R E, g ∘ₗ f = LinearMap.id :=
  (Module.isPseudoInjective_iff_forall_injective.mp ‹_›) f LinearMap.id hf Function.injective_id

end PseudoInjectiveBasic

section JainSinghTheorem
variable {R : Type u} [Ring R] {M E : Type u}
  [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]

/-- Graph-monomorphism descent: if `M × E` is pseudo-injective, then `E` is relatively injective
with respect to `M`. -/
theorem Module.IsPseudoInjective.isRelInjective_of_prod
    (h : Module.IsPseudoInjective R (M × E)) : Module.IsRelInjective R M E where
  isRelInjective_subtype K := (LinearMap.isRelInjective_iff _ _).mpr fun f ↦ by
    let u : K →ₗ[R] M × E := (LinearMap.inl R M E) ∘ₗ K.subtype
    let v : K →ₗ[R] M × E := K.subtype.prod f
    have hu : Function.Injective u :=
      (LinearMap.inl_injective (R := R) (M := M) (M₂ := E)).comp K.injective_subtype
    have hv : Function.Injective v := fun x y hxy ↦ K.injective_subtype (Prod.mk.inj hxy).1
    obtain ⟨g, hg⟩ := (Module.isPseudoInjective_iff_forall_injective.mp h) u v hu hv
    refine ⟨(LinearMap.snd R M E) ∘ₗ g ∘ₗ (LinearMap.inl R M E), LinearMap.ext fun k ↦ ?_⟩
    exact congrArg Prod.snd (LinearMap.congr_fun hg k)

/-- **Jain–Singh's theorem**: a left `R`-module `M` is quasi-injective if and only if `M × M` is
pseudo-injective. -/
theorem Module.isQuasiInjective_iff_isPseudoInjective_prod :
    Module.IsQuasiInjective R M ↔ Module.IsPseudoInjective R (M × M) :=
  ⟨fun h ↦ let _ : Module.IsQuasiInjective R (M × M) := h.prod_self; inferInstance,
    fun h ↦ Module.isQuasiInjective_iff_isRelInjective_self.mpr h.isRelInjective_of_prod⟩

/-- Finite-power form of Jain–Singh's theorem: for every integer `n ≥ 2`, a left `R`-module `M` is
quasi-injective if and only if `Fin n → M` is pseudo-injective. -/
theorem Module.isQuasiInjective_iff_isPseudoInjective_pi {n : ℕ} (hn : 2 ≤ n) :
    Module.IsQuasiInjective R M ↔ Module.IsPseudoInjective R (Fin n → M) := by
  refine ⟨fun h ↦ let _ : Module.IsQuasiInjective R (Fin n → M) := h.pi_fin n; inferInstance,
    fun h ↦ Module.isQuasiInjective_iff_isPseudoInjective_prod.mpr ?_⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  let s : M × M →ₗ[R] (Fin n → M) :=
    (LinearMap.single R (fun _ : Fin n ↦ M) i₀) ∘ₗ (LinearMap.fst R M M) +
      (LinearMap.single R (fun _ : Fin n ↦ M) i₁) ∘ₗ (LinearMap.snd R M M)
  let r : (Fin n → M) →ₗ[R] M × M :=
    (LinearMap.proj i₀).prod (LinearMap.proj i₁)
  refine @Module.IsPseudoInjective.of_leftInverse R _ (Fin n → M) (M × M) _ _ _ _ h s r ?_
  rintro ⟨m₀, m₁⟩
  ext <;> simp [s, r, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]

/-- Positive non-injective witness: `ZMod 4` is a pseudo-injective `ℤ`-module. -/
theorem Module.isPseudoInjective_int_zmod_four : Module.IsPseudoInjective ℤ (ZMod 4) :=
  let _ := Module.isQuasiInjective_int_zmod_four; inferInstance

/-- Negative witness: `ℤ × ℤ` is not a pseudo-injective `ℤ`-module. -/
theorem Module.not_isPseudoInjective_int_prod_int :
    ¬ Module.IsPseudoInjective ℤ (ℤ × ℤ) :=
  Module.isQuasiInjective_iff_isPseudoInjective_prod.not.mp Module.not_isQuasiInjective_int_int

end JainSinghTheorem

/-! ### 3. Left `QI`-rings and Boyle's characterizations -/

section QIRingBasic

/-- An associative unital ring `R` in universe `u` is a **left `QI`-ring** (Boyle) if every
quasi-injective left `R`-module in universe `u` is injective. -/
class Ring.IsQIRing (R : Type u) [Ring R] : Prop where
  /-- Every quasi-injective left `R`-module in universe `u` is injective. -/
  injective_of_isQuasiInjective :
    ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.IsQuasiInjective R M],
      Module.Injective R M

/-- Characterization of `Ring.IsQIRing` via injectivity of all quasi-injective left `R`-modules in
universe `u`. -/
@[grind =]
theorem Ring.isQIRing_iff {R : Type u} [Ring R] :
    Ring.IsQIRing R ↔
      ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.IsQuasiInjective R M],
        Module.Injective R M :=
  ⟨fun h ↦ h.injective_of_isQuasiInjective, fun h ↦ ⟨h⟩⟩

/-- Definitional expansion of `Ring.IsQIRing`. -/
theorem Ring.isQIRing_def (R : Type u) [Ring R] :
    Ring.IsQIRing R =
      (∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.IsQuasiInjective R M],
        Module.Injective R M) :=
  propext Ring.isQIRing_iff

/-- By Osofsky's theorem, every semisimple ring is a left `QI`-ring. -/
instance IsSemisimpleRing.instIsQIRing {R : Type u} [Ring R] [IsSemisimpleRing R] :
    Ring.IsQIRing R :=
  Ring.isQIRing_iff.mpr fun M [AddCommGroup M] [Module R M] [Module.IsQuasiInjective R M] ↦
    (isSemisimpleRing_iff_forall_injective R).mp ‹_› M

end QIRingBasic

section QIRingEquiv
variable {R S : Type u} [Ring R] [Ring S]

/-- Carrier copy equipping an `S`-module `N` with the pullback left `R`-module structure along a
ring equivalence `e : R ≃+* S`, avoiding typeclass diamonds when `R = S`. -/
private structure RingEquivPullback (e : R ≃+* S) (N : Type u) : Type u where
  /-- Underlying element of `N`. -/
  val : N

private instance {e : R ≃+* S} {N : Type u} [AddCommGroup N] :
    AddCommGroup (RingEquivPullback e N) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := congrArg RingEquivPullback.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg RingEquivPullback.mk (zero_add a.val)
  add_zero a := congrArg RingEquivPullback.mk (add_zero a.val)
  nsmul_zero a := congrArg RingEquivPullback.mk ( zero_nsmul a.val)
  nsmul_succ n a := congrArg RingEquivPullback.mk (succ_nsmul a.val n)
  sub_eq_add_neg a b := congrArg RingEquivPullback.mk (sub_eq_add_neg a.val b.val)
  zsmul_zero' a := congrArg RingEquivPullback.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg RingEquivPullback.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg RingEquivPullback.mk (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := congrArg RingEquivPullback.mk (neg_add_cancel a.val)
  add_comm a b := congrArg RingEquivPullback.mk (add_comm a.val b.val)

private instance {e : R ≃+* S} {N : Type u} [SMul S N] :
    SMul R (RingEquivPullback e N) where
  smul r x := ⟨e r • x.val⟩

@[simp]
private lemma val_smul_ringEquivPullback {e : R ≃+* S} {N : Type u} [SMul S N]
    (r : R) (x : RingEquivPullback e N) : (r • x).val = e r • x.val := rfl

private instance {e : R ≃+* S} {N : Type u} [AddCommGroup N] [Module S N] :
    Module R (RingEquivPullback e N) where
  one_smul x := congrArg RingEquivPullback.mk (by rw [map_one, one_smul])
  mul_smul r₁ r₂ x := congrArg RingEquivPullback.mk (by
    rw [val_smul_ringEquivPullback, map_mul, mul_smul])
  smul_zero r := congrArg RingEquivPullback.mk (smul_zero (e r))
  smul_add r x y := congrArg RingEquivPullback.mk (smul_add (e r) x.val y.val)
  add_smul r₁ r₂ x := congrArg RingEquivPullback.mk (by
    simp only [val_smul_ringEquivPullback, map_add, add_smul])
  zero_smul x := congrArg RingEquivPullback.mk (by rw [map_zero, zero_smul])

private def pullLinearMap (e : R ≃+* S) {A B : Type u}
    [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B] (φ : A →ₗ[S] B) :
    RingEquivPullback e A →ₗ[R] RingEquivPullback e B where
  toFun x := ⟨φ x.val⟩
  map_add' x y := congrArg RingEquivPullback.mk (φ.map_add x.val y.val)
  map_smul' r x := congrArg RingEquivPullback.mk (φ.map_smul (e r) x.val)

private def pushLinearMap (e : R ≃+* S) {A B : Type u}
    [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B]
    (ψ : RingEquivPullback e A →ₗ[R] RingEquivPullback e B) : A →ₗ[S] B where
  toFun a := (ψ ⟨a⟩).val
  map_add' a b := congrArg RingEquivPullback.val (ψ.map_add ⟨a⟩ ⟨b⟩)
  map_smul' s a := by
    have hsmul : (⟨s • a⟩ : RingEquivPullback e A) = e.symm s • ⟨a⟩ :=
      congrArg RingEquivPullback.mk (by simp)
    calc
      (ψ ⟨s • a⟩).val = (ψ (e.symm s • ⟨a⟩)).val := by rw [hsmul]
      _ = e (e.symm s) • (ψ ⟨a⟩).val := congrArg RingEquivPullback.val (ψ.map_smul (e.symm s) ⟨a⟩)
      _ = s • (ψ ⟨a⟩).val := by simp

private lemma isQuasiInjective_ringEquivPullback (e : R ≃+* S) {N : Type u}
    [AddCommGroup N] [Module S N] [Module.IsQuasiInjective S N] :
    Module.IsQuasiInjective R (RingEquivPullback e N) where
  isRelInjective_subtype K := (LinearMap.isRelInjective_iff K.subtype _).mpr fun g ↦ by
    let KS : Submodule S N :=
      { carrier := {y : N | (⟨y⟩ : RingEquivPullback e N) ∈ K}
        zero_mem' := K.zero_mem
        add_mem' := fun ha hb ↦ K.add_mem ha hb
        smul_mem' := fun s y hy ↦ by
          have hsmul : (⟨s • y⟩ : RingEquivPullback e N) = e.symm s • ⟨y⟩ :=
            congrArg RingEquivPullback.mk (by simp)
          change (⟨s • y⟩ : RingEquivPullback e N) ∈ K
          rw [hsmul]
          exact K.smul_mem (e.symm s) hy }
    let gS : KS →ₗ[S] N :=
      { toFun := fun y ↦ (g ⟨⟨y.val⟩, y.property⟩).val
        map_add' := fun x y ↦ congrArg RingEquivPullback.val
            (g.map_add ⟨⟨x.val⟩, x.property⟩ ⟨⟨y.val⟩, y.property⟩)
        map_smul' := fun s y ↦ by
          have harg : (⟨⟨s • y.val⟩, KS.smul_mem s y.property⟩ : K) =
              e.symm s • ⟨⟨y.val⟩, y.property⟩ :=
            Subtype.ext (congrArg RingEquivPullback.mk (by simp))
          calc
            (g ⟨⟨s • y.val⟩, KS.smul_mem s y.property⟩).val
                = (g (e.symm s • ⟨⟨y.val⟩, y.property⟩)).val := by rw [harg]
            _ = e (e.symm s) • (g ⟨⟨y.val⟩, y.property⟩).val :=
                congrArg RingEquivPullback.val (g.map_smul (e.symm s) ⟨⟨y.val⟩, y.property⟩)
            _ = s • (g ⟨⟨y.val⟩, y.property⟩).val := by simp }
    obtain ⟨hS, hhS⟩ := (LinearMap.isRelInjective_iff _ _).mp
      (Module.IsQuasiInjective.isRelInjective_subtype KS) gS
    refine ⟨pullLinearMap e hS, LinearMap.ext fun k ↦ ?_⟩
    exact congrArg RingEquivPullback.mk (LinearMap.congr_fun hhS ⟨k.val.val, k.property⟩)

/-- Ring equivalences preserve the left `QI`-ring property. -/
theorem Ring.IsQIRing.of_ringEquiv [Ring.IsQIRing R] (e : R ≃+* S) : Ring.IsQIRing S := by
  refine Ring.isQIRing_iff.mpr fun N [AddCommGroup N] [Module S N]
    [Module.IsQuasiInjective S N] ↦ ?_
  have hQI : Module.IsQuasiInjective R (RingEquivPullback e N) :=
    isQuasiInjective_ringEquivPullback e
  have hInj : Module.Injective R (RingEquivPullback e N) :=
    Ring.IsQIRing.injective_of_isQuasiInjective (RingEquivPullback e N)
  refine ⟨fun ⦃X Y⦄ [AddCommGroup X] [AddCommGroup Y] [Module S X] [Module S Y] f hf g ↦ ?_⟩
  have hf_pull : Function.Injective (pullLinearMap e f) := fun x y hxy ↦
    congrArg RingEquivPullback.mk (hf (congrArg RingEquivPullback.val hxy))
  obtain ⟨hR, hhR⟩ := hInj.out (pullLinearMap e f) hf_pull (pullLinearMap e g)
  exact ⟨pushLinearMap e hR, fun x ↦ congrArg RingEquivPullback.val (hhR ⟨x⟩)⟩

/-- A ring equivalence preserves and reflects `Ring.IsQIRing`. -/
theorem RingEquiv.isQIRing_iff (e : R ≃+* S) : Ring.IsQIRing R ↔ Ring.IsQIRing S :=
  ⟨fun h ↦ @Ring.IsQIRing.of_ringEquiv R S _ _ h e,
    fun h ↦ @Ring.IsQIRing.of_ringEquiv S R _ _ h e.symm⟩

end QIRingEquiv

section QIRingCharacterizations
variable {R : Type u} [Ring R]

/-- Every fully invariant submodule of an injective left `R`-module is quasi-injective. -/
theorem Submodule.IsFullyInvariant.isQuasiInjective_of_injective {E : Type u}
    [AddCommGroup E] [Module R E] [Module.Injective R E] {N : Submodule R E}
    (hN : N.IsFullyInvariant) : Module.IsQuasiInjective R N where
  isRelInjective_subtype K := (LinearMap.isRelInjective_iff _ _).mpr fun g ↦ by
    obtain ⟨φ, hφ⟩ := Module.Injective.out (N.subtype ∘ₗ K.subtype)
      (N.injective_subtype.comp K.injective_subtype) (N.subtype ∘ₗ g)
    refine ⟨φ.restrict (hN φ), LinearMap.ext fun k ↦ N.injective_subtype ?_⟩
    exact hφ k

/-- **Boyle's product characterization of left `QI`-rings**: `R` is a left `QI`-ring if and only if
the binary direct product `M × N` of any two quasi-injective left `R`-modules in universe `u` is
quasi-injective. -/
theorem Ring.isQIRing_iff_forall_isQuasiInjective_prod :
    Ring.IsQIRing R ↔
      ∀ (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
        [Module.IsQuasiInjective R M] [Module.IsQuasiInjective R N],
        Module.IsQuasiInjective R (M × N) := by
  rw [Ring.isQIRing_iff]
  refine ⟨fun h M N _ _ _ _ _ _ ↦ ?_, fun h M _ _ _ ↦ ?_⟩
  · have hM : Module.Injective R M := h M
    have hN : Module.Injective R N := h N
    exact Module.isQuasiInjective_prod_iff.mpr ⟨‹_›, ‹_›, inferInstance, inferInstance⟩
  · obtain ⟨Q, _, _, i, hi⟩ := TauCeti.exists_isInjectiveEnvelope R M
    have hQ_inj : Module.Injective R Q := hi.moduleInjective
    have hQM : Module.IsQuasiInjective R (Q × M) := h Q M
    have hrel : Module.IsRelInjective R Q M :=
      (Module.isQuasiInjective_prod_iff.mp hQM).2.2.1
    obtain ⟨r, hr⟩ := (LinearMap.isRelInjective_iff _ _).mp
      ((Module.isRelInjective_iff_forall_injective.mp hrel) i hi.injective) LinearMap.id
    exact Module.Injective.of_leftInverse hQ_inj i r fun m ↦ LinearMap.congr_fun hr m

/-- **Fully-invariant-summand characterization of left `QI`-rings**: `R` is a left `QI`-ring if and
only if every fully invariant submodule `N` of an injective left `R`-module `E` in universe `u` is a
direct summand of `E`. -/
theorem Ring.isQIRing_iff_forall_isFullyInvariant_exists_isCompl :
    Ring.IsQIRing R ↔
      ∀ (E : Type u) [AddCommGroup E] [Module R E] [Module.Injective R E]
        (N : Submodule R E), N.IsFullyInvariant → ∃ N' : Submodule R E, IsCompl N N' := by
  rw [Ring.isQIRing_iff]
  refine ⟨fun h E _ _ _ N hN ↦ ?_, fun h M _ _ _ ↦ ?_⟩
  · have hN_qi : Module.IsQuasiInjective R N := hN.isQuasiInjective_of_injective
    have hN_inj : Module.Injective R N := h N
    obtain ⟨p, hp⟩ := hN_inj.out N.subtype N.injective_subtype LinearMap.id
    exact ⟨LinearMap.ker p, LinearMap.isCompl_of_proj hp⟩
  · obtain ⟨E, _, _, f, hf⟩ := TauCeti.exists_isInjectiveEnvelope R M
    have hE_inj : Module.Injective R E := hf.moduleInjective
    have hinv : (LinearMap.range f).IsFullyInvariant :=
      (Module.isQuasiInjective_iff_isFullyInvariant_range hf).mp ‹_›
    obtain ⟨N', hcompl⟩ := h E (LinearMap.range f) hinv
    have hrange_inj : Module.Injective R (LinearMap.range f) := Module.Injective.of_isCompl hcompl
    let e : M ≃ₗ[R] LinearMap.range f := LinearEquiv.ofInjective f hf.injective
    exact Module.Injective.of_leftInverse hrange_inj e.toLinearMap e.symm.toLinearMap
      e.symm_apply_apply

/-- Equivalence between closure of quasi-injective left `R`-modules under binary direct products
and complementation of fully invariant submodules of injective left `R`-modules. -/
theorem Ring.forall_isQuasiInjective_prod_iff_forall_isFullyInvariant_exists_isCompl :
    (∀ (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
        [Module.IsQuasiInjective R M] [Module.IsQuasiInjective R N],
        Module.IsQuasiInjective R (M × N)) ↔
      ∀ (E : Type u) [AddCommGroup E] [Module R E] [Module.Injective R E]
        (N : Submodule R E), N.IsFullyInvariant → ∃ N' : Submodule R E, IsCompl N N' :=
  Ring.isQIRing_iff_forall_isQuasiInjective_prod.symm.trans
    Ring.isQIRing_iff_forall_isFullyInvariant_exists_isCompl

variable (R) in
/-- **Three-way characterization of left `QI`-rings** for `R : Type u` (`[Ring R]`):
(1) `R` is a left `QI`-ring (`Ring.IsQIRing R`);
(2) binary direct products `M × N` of quasi-injective left `R`-modules in universe `u` are
    quasi-injective;
(3) every fully invariant submodule `N` of an injective left `R`-module `E` in universe `u` is a
    direct summand of `E`. -/
theorem Ring.isQIRing_tfae :
    List.TFAE
      [Ring.IsQIRing R,
        ∀ (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
          [Module.IsQuasiInjective R M] [Module.IsQuasiInjective R N],
          Module.IsQuasiInjective R (M × N),
        ∀ (E : Type u) [AddCommGroup E] [Module R E] [Module.Injective R E]
          (N : Submodule R E), N.IsFullyInvariant → ∃ N' : Submodule R E, IsCompl N N'] := by
  tfae_have 1 ↔ 2 := Ring.isQIRing_iff_forall_isQuasiInjective_prod
  tfae_have 1 ↔ 3 := Ring.isQIRing_iff_forall_isFullyInvariant_exists_isCompl
  tfae_finish

end QIRingCharacterizations

section QIRingWitnesses

/-- Positive witness: the field `ℚ` is a left `QI`-ring. -/
theorem Ring.isQIRing_rat : Ring.IsQIRing ℚ := inferInstance

/-- Negative witness: `ℤ` is not a left `QI`-ring (`ZMod 4` is quasi-injective over `ℤ` but not
injective). -/
theorem Ring.not_isQIRing_int : ¬ Ring.IsQIRing ℤ := fun h ↦
  Module.not_injective_int_zmod_four
    (@Ring.IsQIRing.injective_of_isQuasiInjective ℤ _ h (ZMod 4) _ _
      Module.isQuasiInjective_int_zmod_four)

end QIRingWitnesses
