module

public import PaperLib.Algebra.OreExtension.SkewPBW.Basic
public import TauCeti.Algebra.OreExtension.Basic

import Mathlib.Tactic.FinCases

/-!
# Skew PBW Extensions: Multi-Index Operators, Transport, and Ore Embedding

Multi-index compositions `sigmaTail`, `sigmaPow`, and `deltaPow`, functorial transport of skew
PBW structures along ring equivalences, and embedding of one-variable Ore extensions
`TauCeti.OreExtension σ δ` as 1-generator SPBW extensions, formalized in Lean with standard
axioms.

## Main declarations

- `SkewPBWExtension.sigmaTail`, `SkewPBWExtension.sigmaPow`, `SkewPBWExtension.deltaPow`:
  multi-index compositions `σ^α = σ₀^{α₀} ∘ ⋯ ∘ σ_{n-1}^{α_{n-1}}` and
  `δ^α = δ₀^{α₀} ∘ ⋯ ∘ δ_{n-1}^{α_{n-1}}`, together with `sigmaPow_injective` and
  `IsBijective.sigmaPow_bijective`.
- `SkewPBWExtension.ringEquiv`: transport of an SPBW extension along ring equivalences
  `eR : R ≃+* R'` and `eA : A ≃+* A'`, preserving `sigma`, `delta`, `sigmaPow`, `deltaPow`,
  `commCoeff`, and `IsBijective`.
- `SkewPBWExtension.ofOreExtension`: canonical 1-indeterminate SPBW structure on a one-variable
  Ore extension `TauCeti.OreExtension σ δ` when `σ` is injective and `R` is nontrivial.

## References

* Karol Herrera, Sebastián Higuera, Andrés Rubiano, *On the annihilator condition for skew PBW
  extensions*, arXiv:2509.09220 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u v u' v'

namespace SkewPBWExtension

section MultiIndexOperators

variable {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}

/-- Tail multi-index composition `(E.sigma k)^[α k] ∘ ⋯ ∘ (E.sigma (n - 1))^[α (n - 1)]`. -/
noncomputable def sigmaTail (E : SkewPBWExtension R A n) (α : Fin n → ℕ) (k : ℕ) : R →+* R :=
  ((List.finRange n).drop k).foldr (fun i acc ↦ (E.sigma i ^ α i).comp acc) (RingHom.id R)

/-- Definitional unfolding of `SkewPBWExtension.sigmaTail`. -/
theorem sigmaTail_def (E : SkewPBWExtension R A n) (α : Fin n → ℕ) (k : ℕ) :
    E.sigmaTail α k =
      ((List.finRange n).drop k).foldr (fun i acc ↦ (E.sigma i ^ α i).comp acc)
        (RingHom.id R) := by
  rw [sigmaTail]

/-- Full multi-index composition `(E.sigma 0)^[α 0] ∘ ⋯ ∘ (E.sigma (n - 1))^[α (n - 1)]`. -/
noncomputable def sigmaPow (E : SkewPBWExtension R A n) (α : Fin n → ℕ) : R →+* R :=
  E.sigmaTail α 0

/-- Tail composition at index `0` equals `E.sigmaPow α`. -/
@[simp]
theorem sigmaTail_zero (E : SkewPBWExtension R A n) (α : Fin n → ℕ) :
    E.sigmaTail α 0 = E.sigmaPow α := by
  rw [sigmaPow]

/-- Definitional unfolding of `SkewPBWExtension.sigmaPow`. -/
theorem sigmaPow_def (E : SkewPBWExtension R A n) (α : Fin n → ℕ) :
    E.sigmaPow α =
      (List.finRange n).foldr (fun i acc ↦ (E.sigma i ^ α i).comp acc) (RingHom.id R) := by
  rw [sigmaPow, sigmaTail, List.drop_zero]

/-- Tail composition at `k ≥ n` is the identity ring homomorphism on `R`. -/
theorem sigmaTail_of_le (E : SkewPBWExtension R A n) (α : Fin n → ℕ) {k : ℕ} (hk : n ≤ k) :
    E.sigmaTail α k = RingHom.id R := by
  have hk' : (List.finRange n).length ≤ k := by simpa using hk
  rw [sigmaTail, List.drop_of_length_le hk', List.foldr_nil]

/-- Factoring `E.sigmaTail α k.val` as `(E.sigma k ^ α k).comp (E.sigmaTail α (k.val + 1))`. -/
theorem sigmaTail_succ (E : SkewPBWExtension R A n) (α : Fin n → ℕ) (k : Fin n) :
    E.sigmaTail α k.val = (E.sigma k ^ α k).comp (E.sigmaTail α (k.val + 1)) := by
  rw [sigmaTail, sigmaTail]
  have hk : k.val < (List.finRange n).length := by simp
  conv_lhs => rw [List.drop_eq_getElem_cons hk]
  simp

/-- Function-level factorization `⇑(E.sigmaTail α k.val) = (E.sigma k)^[α k] ∘ E.sigmaTail α
(k.val + 1)`. -/
theorem sigmaTail_eq_iterate_comp (E : SkewPBWExtension R A n) (α : Fin n → ℕ) (k : Fin n) :
    ⇑(E.sigmaTail α k.val) = (E.sigma k)^[α k] ∘ E.sigmaTail α (k.val + 1) := by
  ext r
  rw [sigmaTail_succ, RingHom.comp_apply, Function.comp_apply, RingHom.coe_pow]

/-- Multi-index composition `E.sigmaPow` at `0` is the identity ring homomorphism on `R`. -/
@[simp, grind =]
theorem sigmaPow_zero (E : SkewPBWExtension R A n) : E.sigmaPow 0 = RingHom.id R := by
  rw [sigmaPow, sigmaTail]
  induction (List.finRange n).drop 0 with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldr_cons, Pi.zero_apply, pow_zero, RingHom.one_def, RingHom.id_comp, ih]

private theorem foldr_sigma_single (E : SkewPBWExtension R A n) (l : List (Fin n))
    (hl : l.Nodup) (i : Fin n) (k : ℕ) :
    l.foldr (fun j acc ↦ (E.sigma j ^ (Pi.single i k : Fin n → ℕ) j).comp acc)
        (RingHom.id R) =
      if i ∈ l then E.sigma i ^ k else RingHom.id R := by
  induction l with
  | nil => simp
  | cons j t ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldr_cons, ih hl.2]
    by_cases hji : j = i
    · subst hji
      simp [hl.1]
    · have hij : i ≠ j := Ne.symm hji
      simp [hij, hji, RingHom.one_def]

/-- Multi-index composition `E.sigmaPow` at `Pi.single i k` equals `(E.sigma i)^[k]` as a function.
-/
theorem sigmaPow_single (E : SkewPBWExtension R A n) (i : Fin n) (k : ℕ) :
    ⇑(E.sigmaPow (Pi.single i k)) = (E.sigma i)^[k] := by
  have h : E.sigmaPow (Pi.single i k) = E.sigma i ^ k := by
    rw [sigmaPow, sigmaTail, List.drop_zero,
      foldr_sigma_single E (List.finRange n) (List.nodup_finRange n) i k]
    simp [List.mem_finRange]
  rw [h, RingHom.coe_pow]

/-- For every multi-index `α : Fin n → ℕ`, `E.sigmaPow α` is injective. -/
theorem sigmaPow_injective (E : SkewPBWExtension R A n) (α : Fin n → ℕ) :
    Function.Injective (E.sigmaPow α) := by
  rw [sigmaPow, sigmaTail]
  induction (List.finRange n).drop 0 with
  | nil => exact Function.injective_id
  | cons i xs ih =>
    rw [List.foldr_cons, RingHom.coe_comp, RingHom.coe_pow]
    exact (E.sigma_injective i).iterate (α i) |>.comp ih

/-- In a bijective SPBW extension, `E.sigmaPow α` is bijective for every `α : Fin n → ℕ`. -/
theorem IsBijective.sigmaPow_bijective {E : SkewPBWExtension R A n} (hE : E.IsBijective)
    (α : Fin n → ℕ) : Function.Bijective (E.sigmaPow α) := by
  rw [isBijective_iff] at hE
  rw [sigmaPow, sigmaTail]
  induction (List.finRange n).drop 0 with
  | nil => exact Function.bijective_id
  | cons i xs ih =>
    rw [List.foldr_cons, RingHom.coe_comp, RingHom.coe_pow]
    exact (hE.1 i).iterate (α i) |>.comp ih

private noncomputable def addMonoidHomIterate (f : R →+ R) : ℕ → (R →+ R)
  | 0 => AddMonoidHom.id R
  | k + 1 => f.comp (addMonoidHomIterate f k)

private theorem coe_addMonoidHomIterate (f : R →+ R) (k : ℕ) :
    ⇑(addMonoidHomIterate f k) = f^[k] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext r
    rw [addMonoidHomIterate, AddMonoidHom.comp_apply, ih, Function.iterate_succ_apply']

/-- Multi-index composition `(E.delta 0)^[α 0] ∘ ⋯ ∘ (E.delta (n - 1))^[α (n - 1)]`. -/
noncomputable def deltaPow (E : SkewPBWExtension R A n) (α : Fin n → ℕ) : R →+ R :=
  (List.finRange n).foldr
    (fun i acc ↦ (addMonoidHomIterate (E.delta i) (α i)).comp acc) (AddMonoidHom.id R)

/-- Function-level foldr characterization of `E.deltaPow α`. -/
theorem deltaPow_apply (E : SkewPBWExtension R A n) (α : Fin n → ℕ) (r : R) :
    E.deltaPow α r =
      ((List.finRange n).foldr (fun i (acc : R → R) ↦ (E.delta i)^[α i] ∘ acc) id) r := by
  rw [deltaPow]
  induction List.finRange n with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.foldr_cons, AddMonoidHom.comp_apply, Function.comp_apply]
    rw [coe_addMonoidHomIterate, ih]

/-- Multi-index composition `E.deltaPow` at `0` is the identity additive endomorphism on `R`. -/
@[simp, grind =]
theorem deltaPow_zero (E : SkewPBWExtension R A n) : E.deltaPow 0 = AddMonoidHom.id R := by
  rw [deltaPow]
  induction List.finRange n with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldr_cons, Pi.zero_apply]
    exact ih

private theorem foldr_delta_single (E : SkewPBWExtension R A n) (l : List (Fin n))
    (hl : l.Nodup) (i : Fin n) (k : ℕ) :
    l.foldr (fun j acc ↦ (addMonoidHomIterate (E.delta j) ((Pi.single i k : Fin n → ℕ) j)).comp
        acc) (AddMonoidHom.id R) =
      if i ∈ l then addMonoidHomIterate (E.delta i) k else AddMonoidHom.id R := by
  induction l with
  | nil => simp
  | cons j t ih =>
    rw [List.nodup_cons] at hl
    rw [List.foldr_cons, ih hl.2]
    by_cases hji : j = i
    · subst hji
      simp [hl.1]
    · have hij : i ≠ j := Ne.symm hji
      simp [hij, hji, addMonoidHomIterate]

/-- Multi-index composition `E.deltaPow` at `Pi.single i k` equals `(E.delta i)^[k]` as a function.
-/
theorem deltaPow_single (E : SkewPBWExtension R A n) (i : Fin n) (k : ℕ) :
    ⇑(E.deltaPow (Pi.single i k)) = (E.delta i)^[k] := by
  have h : E.deltaPow (Pi.single i k) = addMonoidHomIterate (E.delta i) k := by
    rw [deltaPow, foldr_delta_single E (List.finRange n) (List.nodup_finRange n) i k]
    simp [List.mem_finRange]
  rw [h, coe_addMonoidHomIterate]

end MultiIndexOperators

section Transport

variable {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
variable {R' : Type u'} {A' : Type v'} [Ring R'] [Ring A']

private theorem prod_map_ringEquiv (eA : A ≃+* A') (l : List (Fin n)) (f : Fin n → A) :
    (l.map fun i ↦ eA (f i)).prod = eA (l.map f).prod := by
  induction l with
  | nil => simp
  | cons i xs ih => simp [ih]

/-- Transport of an SPBW extension structure along ring equivalences `eR : R ≃+* R'` and
`eA : A ≃+* A'`. -/
noncomputable def ringEquiv (E : SkewPBWExtension R A n) (eR : R ≃+* R') (eA : A ≃+* A') :
    SkewPBWExtension R' A' n where
  toRingHom := (eA : A →+* A').comp (E.toRingHom.comp (eR.symm : R' →+* R))
  injective_toRingHom := eA.injective.comp (E.injective_toRingHom.comp eR.symm.injective)
  var i := eA (E.var i)
  existsUnique_finsupp_sum f' := by
    let f : A := eA.symm f'
    let c : (Fin n → ℕ) →₀ R' := (E.coeff f).mapRange eR (map_zero eR)
    have hmono (α : Fin n → ℕ) :
        (List.ofFn fun i : Fin n ↦ eA (E.var i) ^ α i).prod = eA (E.monomial α) := by
      rw [List.ofFn_eq_map, E.monomial_eq_finRange_prod]
      have hpow : (fun i : Fin n ↦ eA (E.var i) ^ α i) =
          (fun i : Fin n ↦ eA (E.var i ^ α i)) := funext fun i ↦ (map_pow eA _ _).symm
      rw [hpow, prod_map_ringEquiv]
    refine ⟨c, ?_, ?_⟩
    · simp_rw [hmono]
      change f' = ((E.coeff f).mapRange eR (map_zero eR)).sum
        (fun α r' ↦ eA (E.toRingHom (eR.symm r')) * eA (E.monomial α))
      rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
      simp_rw [RingEquiv.symm_apply_apply, ← map_mul]
      rw [← map_finsuppSum eA, E.sum_monomial_eq]
      exact (eA.apply_symm_apply f').symm
    · intro c' hc'
      simp_rw [hmono] at hc'
      let c₀ : (Fin n → ℕ) →₀ R := c'.mapRange eR.symm (map_zero eR.symm)
      have hc₀ : f = c₀.sum (fun α r ↦ E.toRingHom r * E.monomial α) := by
        change eA.symm f' = (c'.mapRange eR.symm (map_zero eR.symm)).sum
          (fun α r ↦ E.toRingHom r * E.monomial α)
        rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
        have hsum : eA (c'.sum fun α r' ↦ E.toRingHom (eR.symm r') * E.monomial α) = f' := by
          rw [map_finsuppSum eA]
          simpa [map_mul] using hc'.symm
        exact eA.symm_apply_eq.mpr hsum.symm
      have heq : c₀ = E.coeff f := (E.coeff_eq_of_sum_eq hc₀).symm
      ext α
      have hα := congr_arg (fun g : (Fin n → ℕ) →₀ R ↦ eR (g α)) heq
      simpa [c, c₀] using hα
  comm_var_scalar i r' hr' := by
    have hr : eR.symm r' ≠ 0 := by
      intro h0
      exact hr' (eR.symm.injective (h0.trans (map_zero eR.symm).symm))
    rcases E.comm_var_scalar i (eR.symm r') hr with ⟨c, hc, b, hcb⟩
    refine ⟨eR c, fun h0 ↦ hc (eR.injective (h0.trans (map_zero eR).symm)), eR b, ?_⟩
    have hmap := congr_arg eA hcb
    simpa [map_sub, map_mul] using hmap
  comm_var_var i j := by
    rcases E.comm_var_var i j with ⟨d, hd, r₀, r, h⟩
    refine ⟨eR d, fun h0 ↦ hd (eR.injective (h0.trans (map_zero eR).symm)),
      eR r₀, fun k ↦ eR (r k), ?_⟩
    have hmap := congr_arg eA h
    simpa [map_sub, map_mul, map_add, map_sum] using hmap

/-- The scalar homomorphism of `E.ringEquiv eR eA`. -/
@[simp]
theorem ringEquiv_toRingHom (E : SkewPBWExtension R A n) (eR : R ≃+* R') (eA : A ≃+* A') :
    (E.ringEquiv eR eA).toRingHom =
      (eA : A →+* A').comp (E.toRingHom.comp (eR.symm : R' →+* R)) := by
  rw [ringEquiv]

/-- The `i`-th indeterminate of `E.ringEquiv eR eA`. -/
@[simp]
theorem ringEquiv_var (E : SkewPBWExtension R A n) (eR : R ≃+* R') (eA : A ≃+* A')
    (i : Fin n) : (E.ringEquiv eR eA).var i = eA (E.var i) := by
  rw [ringEquiv]

/-- Standard monomials of `E.ringEquiv eR eA` are the images under `eA` of those of `E`. -/
@[simp]
theorem ringEquiv_monomial (E : SkewPBWExtension R A n) (eR : R ≃+* R') (eA : A ≃+* A')
    (α : Fin n → ℕ) : (E.ringEquiv eR eA).monomial α = eA (E.monomial α) := by
  rw [monomial_eq_finRange_prod, E.monomial_eq_finRange_prod]
  have hpow : (fun i : Fin n ↦ (E.ringEquiv eR eA).var i ^ α i) =
      (fun i : Fin n ↦ eA (E.var i ^ α i)) := funext fun i ↦ by simp
  rw [hpow, prod_map_ringEquiv]

/-- Left coefficients of `E.ringEquiv eR eA` transport via `eA.symm` and `eR`. -/
@[simp]
theorem ringEquiv_coeff (E : SkewPBWExtension R A n) (eR : R ≃+* R') (eA : A ≃+* A')
    (f' : A') :
    (E.ringEquiv eR eA).coeff f' = (E.coeff (eA.symm f')).mapRange eR (map_zero eR) := by
  refine (E.ringEquiv eR eA).coeff_eq_of_sum_eq ?_
  rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
  simp only [ringEquiv_toRingHom, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
    RingEquiv.symm_apply_apply, ringEquiv_monomial, ← map_mul]
  rw [← map_finsuppSum eA, E.sum_monomial_eq, eA.apply_symm_apply]

/-- Structure endomorphisms of `E.ringEquiv eR eA` conjugate `E.sigma i` by `eR`. -/
@[simp]
theorem ringEquiv_sigma (E : SkewPBWExtension R A n) (eR : R ≃+* R') (eA : A ≃+* A')
    (i : Fin n) (r' : R') :
    (E.ringEquiv eR eA).sigma i r' = eR (E.sigma i (eR.symm r')) := by
  let σ' : R' →+* R' := (eR : R →+* R').comp ((E.sigma i).comp (eR.symm : R' →+* R))
  have h := ((E.ringEquiv eR eA).sigma_delta_unique i σ' (fun x ↦ eR (E.delta i (eR.symm x)))
    fun s' ↦ by
      have h0 := congr_arg eA (E.var_mul_toRingHom i (eR.symm s'))
      simpa [σ', map_add, map_mul] using h0).1
  exact DFunLike.congr_fun h.symm r'

/-- Skew derivations of `E.ringEquiv eR eA` conjugate `E.delta i` by `eR`. -/
@[simp]
theorem ringEquiv_delta (E : SkewPBWExtension R A n) (eR : R ≃+* R') (eA : A ≃+* A')
    (i : Fin n) (r' : R') :
    (E.ringEquiv eR eA).delta i r' = eR (E.delta i (eR.symm r')) := by
  let σ' : R' →+* R' := (eR : R →+* R').comp ((E.sigma i).comp (eR.symm : R' →+* R))
  have h := ((E.ringEquiv eR eA).sigma_delta_unique i σ' (fun x ↦ eR (E.delta i (eR.symm x)))
    fun s' ↦ by
      have h0 := congr_arg eA (E.var_mul_toRingHom i (eR.symm s'))
      simpa [σ', map_add, map_mul] using h0).2 r'
  exact h.symm

/-- Multi-index endomorphisms of `E.ringEquiv eR eA` conjugate `E.sigmaPow α` by `eR`. -/
@[simp]
theorem ringEquiv_sigmaPow (E : SkewPBWExtension R A n) (eR : R ≃+* R') (eA : A ≃+* A')
    (α : Fin n → ℕ) (r' : R') :
    (E.ringEquiv eR eA).sigmaPow α r' = eR (E.sigmaPow α (eR.symm r')) := by
  rw [sigmaPow_def, E.sigmaPow_def]
  suffices h : ∀ (l : List (Fin n)) (x' : R'),
      (l.foldr (fun i acc ↦ ((E.ringEquiv eR eA).sigma i ^ α i).comp acc) (RingHom.id R')) x' =
        eR ((l.foldr (fun i acc ↦ (E.sigma i ^ α i).comp acc) (RingHom.id R)) (eR.symm x')) from
    h (List.finRange n) r'
  intro l x'
  induction l generalizing x' with
  | nil => simp
  | cons i xs ih =>
    simp only [List.foldr_cons, RingHom.comp_apply, RingHom.coe_pow]
    have hiter : ∀ (k : ℕ) (y : R),
        ((E.ringEquiv eR eA).sigma i)^[k] (eR y) = eR ((E.sigma i)^[k] y) := by
      intro k y
      induction k with
      | zero => rfl
      | succ k ihk => simp [Function.iterate_succ_apply', ihk]
    rw [ih, hiter]

/-- Multi-index skew derivations of `E.ringEquiv eR eA` conjugate `E.deltaPow α` by `eR`. -/
@[simp]
theorem ringEquiv_deltaPow (E : SkewPBWExtension R A n) (eR : R ≃+* R') (eA : A ≃+* A')
    (α : Fin n → ℕ) (r' : R') :
    (E.ringEquiv eR eA).deltaPow α r' = eR (E.deltaPow α (eR.symm r')) := by
  rw [deltaPow_apply, E.deltaPow_apply]
  suffices h : ∀ (l : List (Fin n)) (x' : R'),
      (l.foldr (fun i (acc : R' → R') ↦ ((E.ringEquiv eR eA).delta i)^[α i] ∘ acc) id) x' =
        eR ((l.foldr (fun i (acc : R → R) ↦ (E.delta i)^[α i] ∘ acc) id) (eR.symm x')) from
    h (List.finRange n) r'
  intro l x'
  induction l generalizing x' with
  | nil => simp
  | cons i xs ih =>
    simp only [List.foldr_cons, Function.comp_apply]
    have hiter : ∀ (k : ℕ) (y : R),
        ((E.ringEquiv eR eA).delta i)^[k] (eR y) = eR ((E.delta i)^[k] y) := by
      intro k y
      induction k with
      | zero => rfl
      | succ k ihk => simp [Function.iterate_succ_apply', ihk]
    rw [ih, hiter]

/-- Commutation coefficients of `E.ringEquiv eR eA` equal `eR (E.commCoeff i j)`. -/
@[simp]
theorem ringEquiv_commCoeff (E : SkewPBWExtension R A n) (eR : R ≃+* R') (eA : A ≃+* A')
    (i j : Fin n) :
    (E.ringEquiv eR eA).commCoeff i j = eR (E.commCoeff i j) := by
  simp [commCoeff_def, ← map_mul]

/-- Bijectivity of an SPBW extension is invariant under `ringEquiv`. -/
@[simp 1100]
theorem ringEquiv_isBijective_iff (E : SkewPBWExtension R A n) (eR : R ≃+* R') (eA : A ≃+* A') :
    (E.ringEquiv eR eA).IsBijective ↔ E.IsBijective := by
  rw [isBijective_iff, isBijective_iff]
  refine and_congr (forall_congr' fun i ↦ ?_) (forall₂_congr fun i j ↦ ?_)
  · have hfn : ⇑((E.ringEquiv eR eA).sigma i) = eR ∘ E.sigma i ∘ eR.symm := by
      ext r'
      simp
    rw [hfn, eR.bijective.of_comp_iff', Function.Bijective.of_comp_iff _ eR.symm.bijective]
  · simp

end Transport

section OreEmbedding

/-- Embedding a one-variable Ore extension `TauCeti.OreExtension σ δ` (with injective twist `σ`
over a nontrivial ring `R`) as an SPBW extension in `1` indeterminate. -/
noncomputable def ofOreExtension {k R : Type*} [CommSemiring k] [Ring R] [Nontrivial R]
    [Algebra k R] (σ : R →ₐ[k] R) (hσ : Function.Injective σ)
    (δ : TauCeti.SigmaDerivation σ) :
    SkewPBWExtension R (TauCeti.OreExtension σ δ) 1 where
  toRingHom := TauCeti.OreExtension.CRingHom
  injective_toRingHom := TauCeti.OreExtension.CRingHom_injective
  var _ := TauCeti.OreExtension.X
  existsUnique_finsupp_sum f := by
    let e : (Fin 1 → ℕ) ≃ ℕ := Equiv.funUnique (Fin 1) ℕ
    refine ⟨f.toFinsupp.mapDomain e.symm, ?_, ?_⟩
    · simp only [Fin.isValue, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
        mul_one, TauCeti.OreExtension.CRingHom_eq_C, TauCeti.OreExtension.C_mul_X_pow_eq_monomial]
      rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add])]
      have h0 : ∀ x : ℕ, e.symm x 0 = x := fun _ ↦ rfl
      simp_rw [h0]
      simpa [Finsupp.sum, TauCeti.OreExtension.coeff_def] using
        (TauCeti.OreExtension.sum_monomial_eq f).symm
    · intro c' hc'
      simp only [Fin.isValue, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
        mul_one, TauCeti.OreExtension.CRingHom_eq_C,
        TauCeti.OreExtension.C_mul_X_pow_eq_monomial] at hc'
      have hmap : c'.mapDomain e = f.toFinsupp := by
        ext m
        have hm := congr_arg (fun g : TauCeti.OreExtension σ δ ↦ g.coeff m) hc'
        rw [Finsupp.sum, TauCeti.OreExtension.finsetSum_coeff] at hm
        rw [Finsupp.mapDomain_equiv_apply]
        have hsum : (∑ α ∈ c'.support,
            (TauCeti.OreExtension.monomial (σ := σ) (δ := δ) (α 0) (c' α)).coeff m) =
            c' (e.symm m) := by
          simp_rw [TauCeti.OreExtension.coeff_monomial]
          by_cases hmem : e.symm m ∈ c'.support
          · rw [Finset.sum_eq_single (e.symm m)]
            · simp [e]
            · intro α _ hne
              have h0 : α 0 ≠ m := fun hval ↦ hne (by ext i; fin_cases i; exact hval)
              simp [h0]
            · intro hnot
              exact absurd hmem hnot
          · rw [Finsupp.notMem_support_iff.mp hmem]
            refine Finset.sum_eq_zero fun α hα ↦ ?_
            have h0 : α 0 ≠ m := fun hval ↦ hmem (by
              have heq : e.symm m = α := by ext i; fin_cases i; exact hval.symm
              simpa [heq] using hα)
            simp [h0]
        rw [← TauCeti.OreExtension.coeff_def, hm, hsum]
      calc
        c' = (c'.mapDomain e).mapDomain e.symm := by
          ext α
          rw [Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply, Equiv.symm_symm,
            e.symm_apply_apply]
        _ = f.toFinsupp.mapDomain e.symm := by rw [hmap]
  comm_var_scalar _ r hr := by
    refine ⟨σ r, fun h0 ↦ hr (hσ (h0.trans (map_zero σ).symm)), δ r, ?_⟩
    simp [TauCeti.OreExtension.X_mul_C]
  comm_var_var _ _ := by
    refine ⟨1, one_ne_zero, 0, fun _ ↦ 0, ?_⟩
    simp

/-- The scalar homomorphism of `ofOreExtension σ hσ δ` is `TauCeti.OreExtension.CRingHom`. -/
@[simp]
theorem ofOreExtension_toRingHom {k R : Type*} [CommSemiring k] [Ring R] [Nontrivial R]
    [Algebra k R] (σ : R →ₐ[k] R) (hσ : Function.Injective σ)
    (δ : TauCeti.SigmaDerivation σ) :
    (ofOreExtension σ hσ δ).toRingHom = TauCeti.OreExtension.CRingHom := by
  rw [ofOreExtension]

/-- The indeterminate of `ofOreExtension σ hσ δ` is `TauCeti.OreExtension.X`. -/
@[simp]
theorem ofOreExtension_var {k R : Type*} [CommSemiring k] [Ring R] [Nontrivial R]
    [Algebra k R] (σ : R →ₐ[k] R) (hσ : Function.Injective σ)
    (δ : TauCeti.SigmaDerivation σ) (i : Fin 1) :
    (ofOreExtension σ hσ δ).var i = TauCeti.OreExtension.X := by
  rw [ofOreExtension]

/-- The structure endomorphism of `ofOreExtension σ hσ δ` agrees with `σ`. -/
@[simp]
theorem ofOreExtension_sigma {k R : Type*} [CommSemiring k] [Ring R] [Nontrivial R]
    [Algebra k R] (σ : R →ₐ[k] R) (hσ : Function.Injective σ)
    (δ : TauCeti.SigmaDerivation σ) (i : Fin 1) :
    (ofOreExtension σ hσ δ).sigma i = (σ : R →+* R) := by
  refine ((ofOreExtension σ hσ δ).sigma_delta_unique i (σ : R →+* R) δ fun r ↦ ?_).1.symm
  simp [TauCeti.OreExtension.X_mul_C]

/-- The skew derivation of `ofOreExtension σ hσ δ` agrees with `δ`. -/
@[simp]
theorem ofOreExtension_delta {k R : Type*} [CommSemiring k] [Ring R] [Nontrivial R]
    [Algebra k R] (σ : R →ₐ[k] R) (hσ : Function.Injective σ)
    (δ : TauCeti.SigmaDerivation σ) (i : Fin 1) :
    (ofOreExtension σ hσ δ).delta i = δ.toLinearMap.toAddMonoidHom := by
  ext r
  refine ((ofOreExtension σ hσ δ).sigma_delta_unique i (σ : R →+* R) δ fun s ↦ ?_).2 r |>.symm
  simp [TauCeti.OreExtension.X_mul_C]

/-- All commutation coefficients of `ofOreExtension σ hσ δ` equal `1`. -/
@[simp]
theorem ofOreExtension_commCoeff {k R : Type*} [CommSemiring k] [Ring R] [Nontrivial R]
    [Algebra k R] (σ : R →ₐ[k] R) (hσ : Function.Injective σ)
    (δ : TauCeti.SigmaDerivation σ) (i j : Fin 1) :
    (ofOreExtension σ hσ δ).commCoeff i j = 1 := by
  have hij : i = j := Subsingleton.elim i j
  subst hij
  simp

/-- `ofOreExtension σ hσ δ` is bijective if and only if `σ` is bijective. -/
@[simp 1100]
theorem ofOreExtension_isBijective_iff {k R : Type*} [CommSemiring k] [Ring R] [Nontrivial R]
    [Algebra k R] (σ : R →ₐ[k] R) (hσ : Function.Injective σ)
    (δ : TauCeti.SigmaDerivation σ) :
    (ofOreExtension σ hσ δ).IsBijective ↔ Function.Bijective σ := by
  rw [isBijective_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, fun i j hij ↦ absurd hij (by omega)⟩⟩
  · simpa using h.1 0
  · simp [h]

end OreEmbedding

end SkewPBWExtension
