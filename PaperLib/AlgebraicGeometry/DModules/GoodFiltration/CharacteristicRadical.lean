module

public import PaperLib.AlgebraicGeometry.DModules.GoodFiltration.Basic
public import Mathlib.RingTheory.KrullDimension.Module

import PaperLib.AlgebraicGeometry.DModules.GoodFiltration.Equivalence
import PaperLib.RingTheory.KrullDimension.Product

/-!
# Characteristic Radical Invariance and Short-Exact Dimension Additivity

For an almost-commutative filtered `R`-algebra `(A, F)` (`[IsAlmostCommutative F]`) and a filtered
`A`-module `(M, Γ)`, this module defines the characteristic radical ideal
`characteristicRadical F Γ = √(Ann_{gr^F A}(gr^Γ M))` and proves:

- Filtration-independence of `characteristicRadical F Γ` across any two good `F`-module
  filtrations on `M` (`characteristicRadical_eq_of_isGoodModuleFiltration`).
- Identification and filtration-independence of `Module.supportDim` of `AssociatedGradedModule Γ`
  (`supportDim_associatedGradedModule_eq_ringKrullDim_quotient`,
  `supportDim_associatedGradedModule_eq_of_isGoodModuleFiltration`).
- Short-exact intersection identity for `characteristicRadical` and maximum formula for
  `Module.supportDim` over left Noetherian `AssociatedGraded F`
  (`characteristicRadical_eq_inf_of_shortExact`,
  `supportDim_associatedGradedModule_of_shortExact`).

## Main declarations

- `Algebra.Filtration.characteristicRadical`,
  `Algebra.Filtration.characteristicRadical_eq_of_isGoodModuleFiltration`,
  `Algebra.Filtration.supportDim_associatedGradedModule_eq_ringKrullDim_quotient`,
  `Algebra.Filtration.supportDim_associatedGradedModule_eq_of_isGoodModuleFiltration`,
  `Algebra.Filtration.characteristicRadical_eq_inf_of_shortExact`,
  `Algebra.Filtration.supportDim_associatedGradedModule_of_shortExact`.
-/

public section

open scoped DirectSum

namespace Algebra.Filtration

/-! ### Invariance and exact-sequence additivity of the characteristic radical and dimension -/
section CharacteristicRadical
variable {R A M N Q : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
  [AddCommGroup Q] [Module R Q] [Module A Q] [IsScalarTower R A Q]

/-- Characteristic radical ideal
`J^Γ(M) = √(Ann_{AssociatedGraded F}(AssociatedGradedModule Γ))` of an `F`-module filtration `Γ`
over an almost-commutative algebra filtration `F`. -/
noncomputable def characteristicRadical (F : ℕ → Submodule R A) (Γ : ℕ → Submodule R M)
    [IsRingFiltration F (prev F)] [IsAlmostCommutative F]
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)] : Ideal (AssociatedGraded F) :=
  (Module.annihilator (AssociatedGraded F) (AssociatedGradedModule Γ)).radical

/-- Definitional unfolding of `characteristicRadical F Γ` as the radical of the annihilator of
`AssociatedGradedModule Γ`. -/
theorem characteristicRadical_def (F : ℕ → Submodule R A) (Γ : ℕ → Submodule R M)
    [IsRingFiltration F (prev F)] [IsAlmostCommutative F]
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)] :
    characteristicRadical F Γ =
      (Module.annihilator (AssociatedGraded F) (AssociatedGradedModule Γ)).radical := by rfl

/-- Membership in `characteristicRadical F Γ` holds iff some power `s ^ n` annihilates
`AssociatedGradedModule Γ`. -/
@[grind =]
theorem mem_characteristicRadical_iff (F : ℕ → Submodule R A) (Γ : ℕ → Submodule R M)
    [IsRingFiltration F (prev F)] [IsAlmostCommutative F]
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)] (s : AssociatedGraded F) :
    s ∈ characteristicRadical F Γ ↔
      ∃ n : ℕ, ∀ x : AssociatedGradedModule Γ, (s ^ n) • x = 0 := by
  simp only [characteristicRadical_def, Ideal.mem_radical_iff, Module.mem_annihilator]

omit [IsScalarTower R A M] in
private lemma pow_smul_zero_of_symbol_zero_ann (F : ℕ → Submodule R A) (Γ : ℕ → Submodule R M)
    [IsRingFiltration F (prev F)] [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]
    (a : F 0) (hann : ∀ k : ℕ, ∀ m : Γ k, a.val • m.val ∈ modulePrev Γ k) :
    ∀ (l : ℕ) {x : M}, x ∈ Γ l → (a.val ^ (l + 1)) • x = 0
  | 0, x, hx => by
      rw [zero_add, pow_one]
      simpa only [modulePrev_zero, Submodule.mem_bot] using hann 0 ⟨x, hx⟩
  | l + 1, x, hx => by
      have hstep := hann (l + 1) ⟨x, hx⟩
      rw [modulePrev_succ] at hstep; rw [pow_succ, mul_smul]
      exact pow_smul_zero_of_symbol_zero_ann F Γ a hann l hstep

omit [IsScalarTower R A M] in
private lemma pow_smul_mem_of_symbol_pos_ann (F : ℕ → Submodule R A) (Γ : ℕ → Submodule R M)
    [IsRingFiltration F (prev F)] [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]
    {p : ℕ} (hp : 1 ≤ p) (a : F p)
    (hann : ∀ k : ℕ, ∀ m : Γ k, a.val • m.val ∈ modulePrev Γ (p + k)) :
    ∀ (t l : ℕ) {x : M}, x ∈ Γ l → (a.val ^ t) • x ∈ Γ (l + t * (p - 1))
  | 0, _, _, hx => by simpa using hx
  | t + 1, l, _, hx => by
      have h1 := pow_smul_mem_of_symbol_pos_ann F Γ hp a hann t l hx
      have h2 := hann (l + t * (p - 1)) ⟨_, h1⟩
      have hsucc_mul : (t + 1) * (p - 1) = t * (p - 1) + (p - 1) := Nat.succ_mul t (p - 1)
      have hu : p + (l + t * (p - 1)) = (l + (t + 1) * (p - 1)) + 1 := by omega
      rw [hu, modulePrev_succ] at h2; rwa [pow_succ', mul_smul]

private lemma lof_mem_annihilator_of_mem_annihilator (F : ℕ → Submodule R A)
    (Γ : ℕ → Submodule R M) [IsRingFiltration F (prev F)]
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)] {s : AssociatedGraded F}
    (hs : s ∈ Module.annihilator (AssociatedGraded F) (AssociatedGradedModule Γ)) (p : ℕ) :
    DirectSum.lof R ℕ (GradedPiece F) p (s p) ∈
      Module.annihilator (AssociatedGraded F) (AssociatedGradedModule Γ) := by
  rw [Module.mem_annihilator] at hs ⊢; intro x
  induction x using DirectSum.induction_on with
  | zero => simp
  | add _ _ ih₁ ih₂ => rw [smul_add, ih₁, ih₂, add_zero]
  | of k v =>
    obtain ⟨m, rfl⟩ := modulePrincipalSymbol_surjective Γ k v
    obtain ⟨a, ha⟩ := principalSymbol_surjective F p (s p)
    rw [← DirectSum.lof_eq_of R, lof_modulePrincipalSymbol, ← ha, lof_principalSymbol,
      symbol_smul_moduleSymbol, moduleSymbol_eq_zero_iff]
    have h0 := congrArg (fun z : AssociatedGradedModule Γ ↦ z (p + k)) (hs (moduleSymbol Γ k m))
    rwa [smul_moduleSymbol_apply_add, ← ha, gradedModuleSMul_principalSymbol,
      DirectSum.zero_apply, modulePrincipalSymbol_eq_zero_iff] at h0

private lemma pow_symbol_eq (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]
    {p : ℕ} (a : F p) :
    ∀ t : ℕ, ∃ hat : a.val ^ t ∈ F (t * p), (symbol F p a) ^ t = symbol F (t * p) ⟨a.val ^ t, hat⟩
  | 0 => by
      have ha0 : a.val ^ 0 ∈ F (0 * p) := by simpa using SetLike.one_mem_graded F
      refine ⟨ha0, ?_⟩; rw [pow_zero, ← symbol_one F]
      have h0 : 0 * p = 0 := Nat.zero_mul p
      revert ha0; rw [h0]; intro ha0
      exact congrArg (symbol F 0) (Subtype.ext (pow_zero a.val).symm)
  | t + 1 => by
      obtain ⟨hat, hsym⟩ := pow_symbol_eq F a t
      have hdeg : p + t * p = (t + 1) * p := by rw [Nat.succ_mul, Nat.add_comm]
      have hat' : a.val ^ (t + 1) ∈ F ((t + 1) * p) :=
        pow_succ' a.val t ▸ hdeg ▸ SetLike.mul_mem_graded a.property hat
      refine ⟨hat', ?_⟩; rw [pow_succ', hsym, symbol_mul_symbol]
      revert hat'; rw [← hdeg]; intro hat'
      exact congrArg (symbol F (p + t * p)) (Subtype.ext (pow_succ' a.val t).symm)

/-- **Filtration-independence of the characteristic radical**: over an almost-commutative filtered
`R`-algebra `(A, F)`, any two good `F`-module filtrations `Γ` and `Γ'` on `M` have identical
characteristic radical ideals `characteristicRadical F Γ = characteristicRadical F Γ'`. -/
theorem characteristicRadical_eq_of_isGoodModuleFiltration {F : ℕ → Submodule R A}
    {Γ Γ' : ℕ → Submodule R M} [IsRingFiltration F (prev F)] [IsAlmostCommutative F]
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]
    [IsModuleFiltration F (prev F) Γ' (modulePrev Γ')]
    (hgood : IsGoodModuleFiltration F Γ) (hgood' : IsGoodModuleFiltration F Γ') :
    characteristicRadical F Γ = characteristicRadical F Γ' := by
  suffices hsub : ∀ {Γ₁ Γ₂ : ℕ → Submodule R M}
      [IsModuleFiltration F (prev F) Γ₁ (modulePrev Γ₁)]
      [IsModuleFiltration F (prev F) Γ₂ (modulePrev Γ₂)],
      IsGoodModuleFiltration F Γ₁ → IsGoodModuleFiltration F Γ₂ →
        characteristicRadical F Γ₁ ≤ characteristicRadical F Γ₂ from
    le_antisymm (hsub hgood hgood') (hsub hgood' hgood)
  intro Γ₁ Γ₂ _ _ hg₁ hg₂
  rw [characteristicRadical_def, characteristicRadical_def, Ideal.radical_le_radical_iff,
    ← characteristicRadical_def]
  obtain ⟨d, hd⟩ := (areBoundedlyEquivalent_iff Γ₁ Γ₂).mp
    (areBoundedlyEquivalent_of_isGoodModuleFiltration hg₁ hg₂)
  have _ : Module.Finite (AssociatedGraded F) (AssociatedGradedModule Γ₂) :=
    ((isGoodModuleFiltration_iff F Γ₂).mp hg₂).2
  obtain ⟨r, k, x, hspan⟩ := exists_homogeneous_generators_of_finite F Γ₂
  let K : ℕ := Finset.univ.sup k
  let N : ℕ := K + 2 * d + 1
  intro s hs
  classical
  have hsupp : s = ∑ p ∈ DFinsupp.support s, DirectSum.lof R ℕ (GradedPiece F) p (s p) := by
    simpa only [DirectSum.lof_eq_of R] using (DirectSum.sum_support_of s).symm
  rw [hsupp]; refine sum_mem fun p _ ↦ ?_
  have hsp := lof_mem_annihilator_of_mem_annihilator F Γ₁ hs p
  obtain ⟨a, ha⟩ := principalSymbol_surjective F p (s p)
  rw [← ha, lof_principalSymbol] at hsp ⊢
  have hann : ∀ (q : ℕ) (m : Γ₁ q), a.val • m.val ∈ modulePrev Γ₁ (p + q) := fun q m ↦ by
    have h0 := Module.mem_annihilator.mp hsp (moduleSymbol Γ₁ q m)
    rwa [symbol_smul_moduleSymbol, moduleSymbol_eq_zero_iff] at h0
  rw [mem_characteristicRadical_iff]; refine ⟨N, ?_⟩
  suffices hgen_zero : ∀ j : Fin r, ((symbol F p a) ^ N) • moduleSymbol Γ₂ (k j) (x j) = 0 by
    intro z
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (AssociatedGraded F)).mp
      (show z ∈ _ from hspan ▸ Submodule.mem_top)
    rw [Finset.smul_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [← mul_smul, mul_comm, mul_smul, hgen_zero j, smul_zero]
  intro j
  have hxj : (x j).val ∈ Γ₁ (k j + d) := (hd (k j)).2 (x j).property
  have hkj_le : k j ≤ K := Finset.le_sup (Finset.mem_univ j)
  obtain ⟨haN, hsymN⟩ := pow_symbol_eq F a N
  rw [hsymN, symbol_smul_moduleSymbol, moduleSymbol_eq_zero_iff]
  cases p with
  | zero =>
    have hpow0 : (a.val ^ N) • (x j).val = 0 := by
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (by omega : k j + d + 1 ≤ N)
      rw [he, add_comm (k j + d + 1) e, pow_add, mul_smul]
      rw [pow_smul_zero_of_symbol_zero_ann F Γ₁ a (fun q m ↦ by simpa using hann q m) _ hxj,
        smul_zero]
    simp [hpow0]
  | succ p' =>
    have hp1 : 1 ≤ p' + 1 := Nat.succ_pos p'
    have hmem1 := pow_smul_mem_of_symbol_pos_ann F Γ₁ hp1 a hann N (k j + d) hxj
    have hmul : N * (p' + 1) = N * p' + N := Nat.mul_succ N p'
    have hN_def : N = K + 2 * d + 1 := rfl
    obtain ⟨u, hu⟩ : ∃ u : ℕ, N * (p' + 1) + k j = u + 1 := ⟨N * (p' + 1) + k j - 1, by omega⟩
    change (a.val ^ N) • (x j).val ∈ modulePrev Γ₂ (N * (p' + 1) + k j)
    rw [hu, modulePrev_succ]
    have hle_idx : (k j + d) + N * p' ≤ u - d := by omega
    have hud : (u - d) + d = u := by omega
    exact hud ▸ (hd (u - d)).1 (moduleMono Γ₁ hle_idx hmem1)

/-- For a good `F`-module filtration `Γ` over an almost-commutative algebra filtration `F`, the
support Krull dimension of `AssociatedGradedModule Γ` over `AssociatedGraded F` equals
`ringKrullDim (AssociatedGraded F ⧸ characteristicRadical F Γ)`. -/
theorem supportDim_associatedGradedModule_eq_ringKrullDim_quotient {F : ℕ → Submodule R A}
    {Γ : ℕ → Submodule R M} [IsRingFiltration F (prev F)] [IsAlmostCommutative F]
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]
    (hgood : IsGoodModuleFiltration F Γ) :
    Module.supportDim (AssociatedGraded F) (AssociatedGradedModule Γ) =
      ringKrullDim (AssociatedGraded F ⧸ characteristicRadical F Γ) := by
  have := ((isGoodModuleFiltration_iff F Γ).mp hgood).2
  rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator, characteristicRadical_def,
    ringKrullDim_quotient_radical]

/-- **Filtration-independence of the graded support Krull dimension**: for any two good `F`-module
filtrations `Γ` and `Γ'` on `M` over an almost-commutative algebra filtration `F`,
`Module.supportDim (AssociatedGraded F) (AssociatedGradedModule Γ) =
Module.supportDim (AssociatedGraded F) (AssociatedGradedModule Γ')`. -/
theorem supportDim_associatedGradedModule_eq_of_isGoodModuleFiltration {F : ℕ → Submodule R A}
    {Γ Γ' : ℕ → Submodule R M} [IsRingFiltration F (prev F)] [IsAlmostCommutative F]
    [IsModuleFiltration F (prev F) Γ (modulePrev Γ)]
    [IsModuleFiltration F (prev F) Γ' (modulePrev Γ')]
    (hgood : IsGoodModuleFiltration F Γ) (hgood' : IsGoodModuleFiltration F Γ') :
    Module.supportDim (AssociatedGraded F) (AssociatedGradedModule Γ) =
      Module.supportDim (AssociatedGraded F) (AssociatedGradedModule Γ') := by
  rw [supportDim_associatedGradedModule_eq_ringKrullDim_quotient hgood,
    supportDim_associatedGradedModule_eq_ringKrullDim_quotient hgood',
    characteristicRadical_eq_of_isGoodModuleFiltration hgood hgood']

private lemma radical_annihilator_eq_inf_of_exact {S E₁ E₂ E₃ : Type*} [CommRing S]
    [AddCommGroup E₁] [Module S E₁] [AddCommGroup E₂] [Module S E₂]
    [AddCommGroup E₃] [Module S E₃] {f : E₁ →ₗ[S] E₂} {g : E₂ →ₗ[S] E₃}
    (hex : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g) :
    (Module.annihilator S E₂).radical =
      (Module.annihilator S E₁).radical ⊓ (Module.annihilator S E₃).radical := by
  refine le_antisymm (le_inf (Ideal.radical_mono fun s hs ↦ ?_) (Ideal.radical_mono fun s hs ↦ ?_))
    ?_
  · rw [Module.mem_annihilator] at hs ⊢
    exact fun x ↦ hf (by rw [f.map_smul, hs (f x), map_zero])
  · rw [Module.mem_annihilator] at hs ⊢
    intro z; obtain ⟨y, rfl⟩ := hg z; rw [← g.map_smul, hs y, map_zero]
  · rintro s ⟨⟨n₁, hn₁⟩, ⟨n₃, hn₃⟩⟩
    refine Ideal.mem_radical_iff.mpr ⟨n₁ + n₃, Module.mem_annihilator.mpr fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := (hex ((s ^ n₃) • y)).mp
      (by rw [g.map_smul, Module.mem_annihilator.mp hn₃ (g y)])
    rw [pow_add, mul_smul, ← hx, ← f.map_smul, Module.mem_annihilator.mp hn₁ x, map_zero]

/-- **Short exact sequence identity for the characteristic radical**: when `AssociatedGraded F` is
Noetherian, for any short exact sequence `0 → N →[ι] M →[π] Q → 0` of `A`-modules and **any** good
`F`-module filtrations `ΓN`, `ΓM`, `ΓQ` on `N`, `M`, `Q`,
`characteristicRadical F ΓM = characteristicRadical F ΓN ⊓ characteristicRadical F ΓQ`. -/
theorem characteristicRadical_eq_inf_of_shortExact {F : ℕ → Submodule R A}
    {ΓN : ℕ → Submodule R N} {ΓM : ℕ → Submodule R M} {ΓQ : ℕ → Submodule R Q}
    [IsRingFiltration F (prev F)] [IsAlmostCommutative F] [IsNoetherianRing (AssociatedGraded F)]
    [IsModuleFiltration F (prev F) ΓN (modulePrev ΓN)]
    [IsModuleFiltration F (prev F) ΓM (modulePrev ΓM)]
    [IsModuleFiltration F (prev F) ΓQ (modulePrev ΓQ)]
    {ι : N →ₗ[A] M} {π : M →ₗ[A] Q}
    (hex : Function.Exact ι π) (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hgN : IsGoodModuleFiltration F ΓN) (hgM : IsGoodModuleFiltration F ΓM)
    (hgQ : IsGoodModuleFiltration F ΓQ) :
    characteristicRadical F ΓM = characteristicRadical F ΓN ⊓ characteristicRadical F ΓQ := by
  rw [characteristicRadical_eq_of_isGoodModuleFiltration hgN
      (isGoodModuleFiltration_pullback_of_injective hgM hι),
    characteristicRadical_eq_of_isGoodModuleFiltration hgQ
      (isGoodModuleFiltration_pushforward_of_surjective hgM hπ),
    characteristicRadical_def, characteristicRadical_def, characteristicRadical_def]
  exact radical_annihilator_eq_inf_of_exact (S := AssociatedGraded F)
    (E₁ := AssociatedGradedModule (pullbackModuleFiltration ΓM ι))
    (E₂ := AssociatedGradedModule ΓM)
    (E₃ := AssociatedGradedModule (pushforwardModuleFiltration ΓM π))
    (exact_mapAssociatedGradedModule_pullback_pushforward F ΓM hex)
    (injective_mapAssociatedGradedModule_pullback F ΓM hι)
    (surjective_mapAssociatedGradedModule_pushforward F ΓM π)

/-- **Short exact sequence formula for the graded support Krull dimension**: when
`AssociatedGraded F` is Noetherian, for any short exact sequence `0 → N →[ι] M →[π] Q → 0` of
`A`-modules and **any** good `F`-module filtrations `ΓN`, `ΓM`, `ΓQ` on `N`, `M`, `Q`,
`Module.supportDim (AssociatedGraded F) (AssociatedGradedModule ΓM) =
max (Module.supportDim (AssociatedGraded F) (AssociatedGradedModule ΓN))
(Module.supportDim (AssociatedGraded F) (AssociatedGradedModule ΓQ))`. -/
theorem supportDim_associatedGradedModule_of_shortExact {F : ℕ → Submodule R A}
    {ΓN : ℕ → Submodule R N} {ΓM : ℕ → Submodule R M} {ΓQ : ℕ → Submodule R Q}
    [IsRingFiltration F (prev F)] [IsAlmostCommutative F] [IsNoetherianRing (AssociatedGraded F)]
    [IsModuleFiltration F (prev F) ΓN (modulePrev ΓN)]
    [IsModuleFiltration F (prev F) ΓM (modulePrev ΓM)]
    [IsModuleFiltration F (prev F) ΓQ (modulePrev ΓQ)]
    {ι : N →ₗ[A] M} {π : M →ₗ[A] Q}
    (hex : Function.Exact ι π) (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hgN : IsGoodModuleFiltration F ΓN) (hgM : IsGoodModuleFiltration F ΓM)
    (hgQ : IsGoodModuleFiltration F ΓQ) :
    Module.supportDim (AssociatedGraded F) (AssociatedGradedModule ΓM) =
      max (Module.supportDim (AssociatedGraded F) (AssociatedGradedModule ΓN))
        (Module.supportDim (AssociatedGraded F) (AssociatedGradedModule ΓQ)) := by
  rw [supportDim_associatedGradedModule_eq_ringKrullDim_quotient hgM,
    supportDim_associatedGradedModule_eq_ringKrullDim_quotient hgN,
    supportDim_associatedGradedModule_eq_ringKrullDim_quotient hgQ,
    characteristicRadical_eq_inf_of_shortExact hex hι hπ hgN hgM hgQ,
    ringKrullDim_quotient_inf]
end CharacteristicRadical

end Algebra.Filtration
