module

public import PaperLib.Algebra.OreExtension.SkewPBW.NormalForm
public import PaperLib.RingTheory.Idempotents.CentralBoolean

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Skew PBW Extensions: Compatibility, `Σ`-Rigidity, and Condition `(SA1)`

Compatibility properties (`IsSigmaCompatible`, `IsDeltaCompatible`, `IsSigmaDeltaCompatible`),
`Σ`-rigidity (`IsSigmaRigid`), the skew Armendariz condition (`IsSA1`), transport along ring
isomorphisms, Reyes–Suárez zero-product permanence and rigidity theorems, idempotent centrality
under `(Σ, Δ)`-compatibility and `(SA1)`, and noncommutative Weyl algebra witnesses, formalized in
standard Lean axioms.

## Main declarations

- `SkewPBWExtension.IsSigmaCompatible`, `SkewPBWExtension.IsDeltaCompatible`,
  `SkewPBWExtension.IsSigmaDeltaCompatible`, `SkewPBWExtension.IsSigmaRigid`,
  `SkewPBWExtension.IsSA1`: structural predicates and single-index / transport characterizations.
- `SkewPBWExtension.IsSigmaDeltaCompatible.mul_sigmaPow_eq_zero`,
  `SkewPBWExtension.IsSigmaDeltaCompatible.sigmaPow_mul_eq_zero`,
  `SkewPBWExtension.IsSigmaDeltaCompatible.sigmaPow_mul_deltaPow_eq_zero`,
  `SkewPBWExtension.IsSigmaDeltaCompatible.deltaPow_mul_sigmaPow_eq_zero`,
  `SkewPBWExtension.IsSigmaDeltaCompatible.word_mul_eq_zero`: zero-product permanence across
  multi-index operators and PBW words.
- `SkewPBWExtension.IsSigmaDeltaCompatible.sigma_idempotent`,
  `SkewPBWExtension.IsSigmaDeltaCompatible.delta_idempotent`,
  `SkewPBWExtension.IsSigmaDeltaCompatible.commute_toRingHom_of_isIdempotentElem`,
  `SkewPBWExtension.IsSigmaDeltaCompatible.coeff_mul_toRingHom_of_isIdempotentElem`: idempotent
  invariance and commutation properties.
- `SkewPBWExtension.IsSigmaRigid.isReduced`,
  `SkewPBWExtension.IsSigmaRigid.toIsSigmaDeltaCompatible`,
  `SkewPBWExtension.IsSigmaRigid.isSA1`,
  `SkewPBWExtension.IsSigmaDeltaCompatible.isIdempotentCentral_of_isSA1`,
  `SkewPBWExtension.IsSigmaRigid.isIdempotentCentral`: rigidity implies reducedness,
  compatibility, `(SA1)`, and abelianness of the extension ring.
- `SkewPBWExtension.weylSPBW`, `SkewPBWExtension.weylSPBW_isSigmaRigid`,
  `SkewPBWExtension.weylAlgebra_isIdempotentCentral`,
  `SkewPBWExtension.exists_isSigmaDeltaCompatible_not_commute_idempotent`: Weyl algebra and
  matrix-ring sharpness witnesses.

## References

* Karol Herrera, Sebastián Higuera, Andrés Rubiano, *On the annihilator condition for skew PBW
  extensions*, arXiv:2509.09220 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u v u' v'

namespace SkewPBWExtension

section CompatibilityRigidityAndSA1

variable {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}
variable {R' : Type u'} {A' : Type v'} [Ring R'] [Ring A']

private theorem prod_map_eq_one_of_forall {ι : Type*} (l : List ι) (f : ι → A)
    (hf : ∀ i ∈ l, f i = 1) : (l.map f).prod = 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [hf x (by simp), one_mul, ih (fun i hi ↦ hf i (by simp [hi]))]

/-- `Σ`-compatibility: `a * E.sigmaPow α b = 0 ↔ a * b = 0` for all `a, b : R`, `α : Fin n → ℕ`. -/
def IsSigmaCompatible (E : SkewPBWExtension R A n) : Prop :=
  ∀ (a b : R) (α : Fin n → ℕ), a * E.sigmaPow α b = 0 ↔ a * b = 0

/-- Characterization of `SkewPBWExtension.IsSigmaCompatible`. -/
@[grind =]
theorem isSigmaCompatible_iff (E : SkewPBWExtension R A n) :
    E.IsSigmaCompatible ↔ ∀ (a b : R) (α : Fin n → ℕ), a * E.sigmaPow α b = 0 ↔ a * b = 0 :=
  Iff.rfl

private theorem mul_foldr_sigma_eq_zero_iff (E : SkewPBWExtension R A n)
    (hσ : ∀ (a b : R) (i : Fin n), a * E.sigma i b = 0 ↔ a * b = 0)
    (α : Fin n → ℕ) (l : List (Fin n)) (a b : R) :
    a * (l.foldr (fun i acc ↦ (E.sigma i ^ α i).comp acc) (RingHom.id R) b) = 0 ↔ a * b = 0 := by
  have hiter : ∀ (i : Fin n) (k : ℕ) (x y : R), x * (E.sigma i)^[k] y = 0 ↔ x * y = 0 := by
    intro i k x y
    induction k generalizing y with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hσ x _ i, ih]
  induction l generalizing b with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldr_cons, RingHom.comp_apply, RingHom.coe_pow, hiter i (α i)]
    exact ih b

/-- Single-index characterization of `SkewPBWExtension.IsSigmaCompatible`. -/
theorem isSigmaCompatible_iff_forall_index (E : SkewPBWExtension R A n) :
    E.IsSigmaCompatible ↔ ∀ (a b : R) (i : Fin n), a * E.sigma i b = 0 ↔ a * b = 0 := by
  refine ⟨fun h a b i ↦ ?_, fun h a b α ↦ ?_⟩
  · simpa [E.sigmaPow_single i 1] using h a b (Pi.single i 1)
  · rw [E.sigmaPow_def]
    exact E.mul_foldr_sigma_eq_zero_iff h α (List.finRange n) a b

/-- `Δ`-compatibility: `a * b = 0 → a * E.deltaPow β b = 0` for all `a, b : R`, `β : Fin n → ℕ`. -/
def IsDeltaCompatible (E : SkewPBWExtension R A n) : Prop :=
  ∀ (a b : R) (β : Fin n → ℕ), a * b = 0 → a * E.deltaPow β b = 0

/-- Characterization of `SkewPBWExtension.IsDeltaCompatible`. -/
@[grind =]
theorem isDeltaCompatible_iff (E : SkewPBWExtension R A n) :
    E.IsDeltaCompatible ↔ ∀ (a b : R) (β : Fin n → ℕ), a * b = 0 → a * E.deltaPow β b = 0 :=
  Iff.rfl

/-- Single-index characterization of `SkewPBWExtension.IsDeltaCompatible`. -/
theorem isDeltaCompatible_iff_forall_index (E : SkewPBWExtension R A n) :
    E.IsDeltaCompatible ↔ ∀ (a b : R) (i : Fin n), a * b = 0 → a * E.delta i b = 0 := by
  refine ⟨fun h a b i hab ↦ ?_, fun h a b β hab ↦ ?_⟩
  · simpa [E.deltaPow_single i 1] using h a b (Pi.single i 1) hab
  · have hiter : ∀ (i : Fin n) (k : ℕ) (x y : R), x * y = 0 → x * (E.delta i)^[k] y = 0 := by
      intro i k x y hxy
      induction k with
      | zero => exact hxy
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact h x _ i ih
    rw [E.deltaPow_apply]
    induction (List.finRange n) with
    | nil => exact hab
    | cons i xs ih =>
      rw [List.foldr_cons, Function.comp_apply]
      exact hiter i (β i) a _ ih

/-- `(Σ, Δ)`-compatibility: conjunction of `IsSigmaCompatible` and `IsDeltaCompatible`. -/
def IsSigmaDeltaCompatible (E : SkewPBWExtension R A n) : Prop :=
  E.IsSigmaCompatible ∧ E.IsDeltaCompatible

/-- Characterization of `SkewPBWExtension.IsSigmaDeltaCompatible`. -/
@[simp, grind =]
theorem isSigmaDeltaCompatible_iff (E : SkewPBWExtension R A n) :
    E.IsSigmaDeltaCompatible ↔ E.IsSigmaCompatible ∧ E.IsDeltaCompatible :=
  Iff.rfl

/-- `Σ`-rigidity: `a * E.sigmaPow α a = 0 → a = 0` for all `a : R` and `α : Fin n → ℕ`. -/
def IsSigmaRigid (E : SkewPBWExtension R A n) : Prop :=
  ∀ (a : R) (α : Fin n → ℕ), a * E.sigmaPow α a = 0 → a = 0

/-- Characterization of `SkewPBWExtension.IsSigmaRigid`. -/
@[grind =]
theorem isSigmaRigid_iff (E : SkewPBWExtension R A n) :
    E.IsSigmaRigid ↔ ∀ (a : R) (α : Fin n → ℕ), a * E.sigmaPow α a = 0 → a = 0 :=
  Iff.rfl

private theorem rigid_mul_map_eq_zero_iff {σ : R →+* R}
    (hσ : ∀ a : R, a * σ a = 0 → a = 0) (a b : R) : a * σ b = 0 ↔ a * b = 0 := by
  have hsq : ∀ x : R, x * x = 0 → x = 0 := fun x hx ↦ hσ x <| hσ (x * σ x) <| by
    rw [map_mul, ← mul_assoc, mul_assoc x (σ x) (σ x), ← map_mul, hx, map_zero, mul_zero, zero_mul]
  have hcomm0 : ∀ x y : R, x * y = 0 → y * x = 0 := fun x y hxy ↦
    hsq (y * x) (by rw [mul_assoc, ← mul_assoc x y x, hxy, zero_mul, mul_zero])
  refine ⟨fun h ↦ hcomm0 _ _ (hσ (b * a) ?_), fun h ↦ hσ (a * σ b) ?_⟩
  · rw [map_mul, ← mul_assoc, mul_assoc b a (σ b), h, mul_zero, zero_mul]
  · rw [map_mul, ← mul_assoc, mul_assoc a (σ b) (σ a), ← map_mul, hcomm0 a b h, map_zero,
      mul_zero, zero_mul]

/-- Single-index characterization of `SkewPBWExtension.IsSigmaRigid` for `n > 0`. -/
theorem isSigmaRigid_iff_forall_index (E : SkewPBWExtension R A n) [NeZero n] :
    E.IsSigmaRigid ↔ ∀ (a : R) (i : Fin n), a * E.sigma i a = 0 → a = 0 := by
  refine ⟨fun h a i ha ↦ ?_, fun h a α ha ↦ ?_⟩
  · have h1 := h a (Pi.single i 1)
    rw [E.sigmaPow_single i 1, Function.iterate_one] at h1
    exact h1 ha
  · have hcomp : ∀ {σ₁ σ₂ : R →+* R}, (∀ x, x * σ₁ x = 0 → x = 0) →
        (∀ x, x * σ₂ x = 0 → x = 0) → ∀ x, x * (σ₁.comp σ₂) x = 0 → x = 0 :=
      fun {σ₁ σ₂} h1 h2 x hx ↦ h2 x ((rigid_mul_map_eq_zero_iff h1 x (σ₂ x)).mp hx)
    have hid : ∀ x : R, x * RingHom.id R x = 0 → x = 0 := by
      let i₀ : Fin n := ⟨0, NeZero.pos n⟩
      intro x hx
      exact h x i₀ <| h (x * E.sigma i₀ x) i₀ <| by
        rw [map_mul, ← mul_assoc, mul_assoc x (E.sigma i₀ x), ← map_mul,
          show x * x = 0 from hx, map_zero, mul_zero, zero_mul]
    have hpow : ∀ (i : Fin n) (k : ℕ) (x : R), x * (E.sigma i ^ k) x = 0 → x = 0 := fun i k ↦ by
      induction k with
      | zero => exact hid
      | succ k ih => rw [pow_succ']; exact hcomp (fun x ↦ h x i) ih
    have hfold : ∀ (l : List (Fin n)) (x : R),
        x * (l.foldr (fun i acc ↦ (E.sigma i ^ α i).comp acc) (RingHom.id R)) x = 0 → x = 0 := by
      intro l
      induction l with
      | nil => exact hid
      | cons i xs ih => rw [List.foldr_cons]; exact hcomp (hpow i (α i)) ih
    rw [E.sigmaPow_def] at ha
    exact hfold (List.finRange n) a ha

/-- Condition `(SA1)` (skew Armendariz): `f * g = 0 → ∀ α β, E.coeff f α * E.coeff g β = 0`. -/
def IsSA1 (E : SkewPBWExtension R A n) : Prop :=
  ∀ (f g : A), f * g = 0 → ∀ α β : Fin n → ℕ, E.coeff f α * E.coeff g β = 0

/-- Characterization of `SkewPBWExtension.IsSA1`. -/
@[grind =]
theorem isSA1_iff (E : SkewPBWExtension R A n) :
    E.IsSA1 ↔ ∀ (f g : A), f * g = 0 → ∀ α β : Fin n → ℕ, E.coeff f α * E.coeff g β = 0 :=
  Iff.rfl

/-- `Σ`-compatibility is invariant under `ringEquiv`. -/
@[simp 1100]
theorem ringEquiv_isSigmaCompatible_iff (E : SkewPBWExtension R A n)
    (eR : R ≃+* R') (eA : A ≃+* A') :
    (E.ringEquiv eR eA).IsSigmaCompatible ↔ E.IsSigmaCompatible := by
  rw [isSigmaCompatible_iff, isSigmaCompatible_iff]
  refine ⟨fun h a b α ↦ ?_, fun h a' b' α ↦ ?_⟩
  · have h0 := h (eR a) (eR b) α
    simp only [ringEquiv_sigmaPow, RingEquiv.symm_apply_apply, ← map_mul,
      map_eq_zero_iff eR eR.injective] at h0
    exact h0
  · have h0 := h (eR.symm a') (eR.symm b') α
    rw [ringEquiv_sigmaPow, ← map_eq_zero_iff eR.symm eR.symm.injective, map_mul,
      RingEquiv.symm_apply_apply]
    rw [← map_eq_zero_iff eR.symm eR.symm.injective, map_mul]
    exact h0

/-- `Δ`-compatibility is invariant under `ringEquiv`. -/
@[simp 1100]
theorem ringEquiv_isDeltaCompatible_iff (E : SkewPBWExtension R A n)
    (eR : R ≃+* R') (eA : A ≃+* A') :
    (E.ringEquiv eR eA).IsDeltaCompatible ↔ E.IsDeltaCompatible := by
  rw [isDeltaCompatible_iff, isDeltaCompatible_iff]
  refine ⟨fun h a b β hab ↦ ?_, fun h a' b' β hab ↦ ?_⟩
  · have h0 := h (eR a) (eR b) β (by rw [← map_mul, hab, map_zero])
    simp only [ringEquiv_deltaPow, RingEquiv.symm_apply_apply, ← map_mul,
      map_eq_zero_iff eR eR.injective] at h0
    exact h0
  · have h0 := h (eR.symm a') (eR.symm b') β (by rw [← map_mul, hab, map_zero])
    rw [ringEquiv_deltaPow, ← map_eq_zero_iff eR.symm eR.symm.injective, map_mul,
      RingEquiv.symm_apply_apply]
    exact h0

/-- `(Σ, Δ)`-compatibility is invariant under `ringEquiv`. -/
@[simp 1100]
theorem ringEquiv_isSigmaDeltaCompatible_iff (E : SkewPBWExtension R A n)
    (eR : R ≃+* R') (eA : A ≃+* A') :
    (E.ringEquiv eR eA).IsSigmaDeltaCompatible ↔ E.IsSigmaDeltaCompatible := by
  rw [isSigmaDeltaCompatible_iff, isSigmaDeltaCompatible_iff,
    ringEquiv_isSigmaCompatible_iff, ringEquiv_isDeltaCompatible_iff]

/-- `Σ`-rigidity is invariant under `ringEquiv`. -/
@[simp 1100]
theorem ringEquiv_isSigmaRigid_iff (E : SkewPBWExtension R A n)
    (eR : R ≃+* R') (eA : A ≃+* A') :
    (E.ringEquiv eR eA).IsSigmaRigid ↔ E.IsSigmaRigid := by
  rw [isSigmaRigid_iff, isSigmaRigid_iff]
  refine ⟨fun h a α ha ↦ ?_, fun h a' α ha' ↦ ?_⟩
  · have h0 := h (eR a) α (by
      rw [ringEquiv_sigmaPow, RingEquiv.symm_apply_apply, ← map_mul, ha, map_zero])
    exact eR.injective (h0.trans (map_zero eR).symm)
  · have h0 := h (eR.symm a') α (by
      rw [ringEquiv_sigmaPow, ← map_eq_zero_iff eR.symm eR.symm.injective, map_mul,
        RingEquiv.symm_apply_apply] at ha'
      exact ha')
    exact eR.symm.injective (h0.trans (map_zero eR.symm).symm)

/-- Condition `(SA1)` is invariant under `ringEquiv`. -/
@[simp 1100]
theorem ringEquiv_isSA1_iff (E : SkewPBWExtension R A n)
    (eR : R ≃+* R') (eA : A ≃+* A') :
    (E.ringEquiv eR eA).IsSA1 ↔ E.IsSA1 := by
  rw [isSA1_iff, isSA1_iff]
  refine ⟨fun h f g hfg α β ↦ ?_, fun h f' g' hfg α β ↦ ?_⟩
  · have h0 := h (eA f) (eA g) (by rw [← map_mul, hfg, map_zero]) α β
    simp only [ringEquiv_coeff, Finsupp.mapRange_apply, RingEquiv.symm_apply_apply, ← map_mul,
      map_eq_zero_iff eR eR.injective] at h0
    exact h0
  · have h0 := h (eA.symm f') (eA.symm g') (by rw [← map_mul, hfg, map_zero]) α β
    simp only [ringEquiv_coeff, Finsupp.mapRange_apply]
    rw [← map_eq_zero_iff eR.symm eR.symm.injective, map_mul,
      RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
    exact h0

/-- **Reyes–Suárez (2018) Proposition 3.8(1)**: `a * b = 0 → a * E.sigmaPow α b = 0`. -/
theorem IsSigmaDeltaCompatible.mul_sigmaPow_eq_zero {E : SkewPBWExtension R A n}
    (hE : E.IsSigmaDeltaCompatible) {a b : R} (hab : a * b = 0) (α : Fin n → ℕ) :
    a * E.sigmaPow α b = 0 :=
  (hE.1 a b α).mpr hab

/-- **Reyes–Suárez (2018) Proposition 3.8(2)**: `a * b = 0 → E.sigmaPow α a * b = 0`. -/
theorem IsSigmaDeltaCompatible.sigmaPow_mul_eq_zero {E : SkewPBWExtension R A n}
    (hE : E.IsSigmaDeltaCompatible) {a b : R} (hab : a * b = 0) (α : Fin n → ℕ) :
    E.sigmaPow α a * b = 0 :=
  (hE.1 (E.sigmaPow α a) b α).mp (by rw [← map_mul, hab, map_zero])

/-- **Reyes–Suárez (2018) Proposition 3.8(3)**: `E.sigmaPow α a * b = 0 → a * b = 0`. -/
theorem IsSigmaDeltaCompatible.mul_eq_zero_of_sigmaPow_mul_eq_zero {E : SkewPBWExtension R A n}
    (hE : E.IsSigmaDeltaCompatible) {a b : R} {α : Fin n → ℕ} (h : E.sigmaPow α a * b = 0) :
    a * b = 0 :=
  E.sigmaPow_injective α (by rw [map_mul, (hE.1 (E.sigmaPow α a) b α).mpr h, map_zero])

/-- **Reyes–Suárez (2018) Proposition 3.8(4)**:
`a * b = 0 → E.sigmaPow α a * E.deltaPow β b = 0`. -/
theorem IsSigmaDeltaCompatible.sigmaPow_mul_deltaPow_eq_zero {E : SkewPBWExtension R A n}
    (hE : E.IsSigmaDeltaCompatible) {a b : R} (hab : a * b = 0) (α β : Fin n → ℕ) :
    E.sigmaPow α a * E.deltaPow β b = 0 :=
  hE.sigmaPow_mul_eq_zero (hE.2 a b β hab) α

/-- **Reyes–Suárez (2018) Proposition 3.8(5)**:
`a * b = 0 → E.deltaPow α a * E.sigmaPow β b = 0`. -/
theorem IsSigmaDeltaCompatible.deltaPow_mul_sigmaPow_eq_zero {E : SkewPBWExtension R A n}
    (hE : E.IsSigmaDeltaCompatible) {a b : R} (hab : a * b = 0) (α β : Fin n → ℕ) :
    E.deltaPow α a * E.sigmaPow β b = 0 := by
  have hsingle : ∀ (i : Fin n) (x y : R), x * y = 0 → E.delta i x * y = 0 := fun i x y hxy ↦ by
    have hmul : E.sigma i x * E.delta i y + E.delta i x * y = 0 := by
      rw [← E.delta_mul i x y, hxy, map_zero]
    have h1 : E.sigma i x * E.delta i y = 0 := by
      simpa [E.sigmaPow_single i 1, E.deltaPow_single i 1] using
        hE.sigmaPow_mul_deltaPow_eq_zero hxy (Pi.single i 1) (Pi.single i 1)
    simpa [h1] using hmul
  have hiter : ∀ (i : Fin n) (k : ℕ) (x y : R),
      x * y = 0 → (E.delta i)^[k] x * y = 0 := by
    intro i k x y hxy
    induction k generalizing x with
    | zero => exact hxy
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hsingle i _ y (ih x hxy)
  have hdelta : ∀ (l : List (Fin n)) (x : R), x * b = 0 →
      ((l.foldr (fun i (acc : R → R) ↦ (E.delta i)^[α i] ∘ acc) id) x) * b = 0 := by
    intro l
    induction l with
    | nil => intro x hxb; exact hxb
    | cons i xs ih =>
      intro x hxb
      rw [List.foldr_cons, Function.comp_apply]
      exact hiter i (α i) _ b (ih x hxb)
  rw [E.deltaPow_apply]
  exact hE.mul_sigmaPow_eq_zero (hdelta (List.finRange n) a hab) β

/-- Under `(Σ, Δ)`-compatibility, every `E.sigma i` fixes every idempotent `e : R`. -/
theorem IsSigmaDeltaCompatible.sigma_idempotent {E : SkewPBWExtension R A n}
    (hE : E.IsSigmaDeltaCompatible) {e : R} (he : IsIdempotentElem e) (i : Fin n) :
    E.sigma i e = e := by
  have h1 : E.sigma i e * (1 - e) = 0 := by
    simpa [E.sigmaPow_single i 1] using hE.sigmaPow_mul_eq_zero he.mul_one_sub_self (Pi.single i 1)
  have h2 : E.sigma i (1 - e) * e = 0 := by
    simpa [E.sigmaPow_single i 1] using hE.sigmaPow_mul_eq_zero he.one_sub_mul_self (Pi.single i 1)
  rw [map_sub, map_one, sub_mul, one_mul, sub_eq_zero] at h2
  rw [mul_sub, mul_one, sub_eq_zero] at h1
  exact h1.trans h2.symm

/-- Under `(Σ, Δ)`-compatibility, every `E.delta i` annihilates every idempotent `e : R`. -/
theorem IsSigmaDeltaCompatible.delta_idempotent {E : SkewPBWExtension R A n}
    (hE : E.IsSigmaDeltaCompatible) {e : R} (he : IsIdempotentElem e) (i : Fin n) :
    E.delta i e = 0 := by
  have h1 : e * E.delta i (1 - e) = 0 := by
    simpa [E.deltaPow_single i 1] using hE.2 e (1 - e) (Pi.single i 1) he.mul_one_sub_self
  have h2 : (1 - e) * E.delta i e = 0 := by
    simpa [E.deltaPow_single i 1] using hE.2 (1 - e) e (Pi.single i 1) he.one_sub_mul_self
  rw [map_sub, E.delta_one, zero_sub, mul_neg, neg_eq_zero] at h1
  rw [sub_mul, one_mul, h1, sub_zero] at h2
  exact h2

/-- Under `(Σ, Δ)`-compatibility, `E.toRingHom e` commutes with every standard monomial
`E.monomial α` whenever `e : R` is idempotent. -/
theorem IsSigmaDeltaCompatible.commute_monomial_toRingHom_of_isIdempotentElem
    {E : SkewPBWExtension R A n} (hE : E.IsSigmaDeltaCompatible) {e : R}
    (he : IsIdempotentElem e) (α : Fin n → ℕ) :
    Commute (E.toRingHom e) (E.monomial α) := by
  have hvar : ∀ i : Fin n, Commute (E.toRingHom e) (E.var i) := fun i ↦ by
    rw [commute_iff_eq]
    symm
    rw [E.var_mul_toRingHom i e, hE.sigma_idempotent he i, hE.delta_idempotent he i,
      map_zero, add_zero]
  rw [monomial_eq_finRange_prod]
  induction (List.finRange n) with
  | nil => simp [Commute.one_right]
  | cons i xs ih =>
    rw [List.map_cons, List.prod_cons]
    exact ((hvar i).pow_right (α i)).mul_right ih

/-- Under `(Σ, Δ)`-compatibility, right multiplication by `E.toRingHom e` for an idempotent
`e : R` acts on left coefficients by right multiplication by `e`. -/
theorem IsSigmaDeltaCompatible.coeff_mul_toRingHom_of_isIdempotentElem
    {E : SkewPBWExtension R A n} (hE : E.IsSigmaDeltaCompatible) {e : R}
    (he : IsIdempotentElem e) (f : A) (α : Fin n → ℕ) :
    E.coeff (f * E.toRingHom e) α = E.coeff f α * e := by
  have hsum : f * E.toRingHom e =
      ((E.coeff f).mapRange (· * e) (zero_mul e)).sum
        (fun β r ↦ E.toRingHom r * E.monomial β) := by
    rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
    conv_lhs => rw [← E.sum_monomial_eq f, Finsupp.sum, Finset.sum_mul]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [mul_assoc, (hE.commute_monomial_toRingHom_of_isIdempotentElem he β).symm.eq,
      ← mul_assoc, ← map_mul]
  rw [E.coeff_eq_of_sum_eq hsum, Finsupp.mapRange_apply]

/-- Under `(Σ, Δ)`-compatibility, `E.toRingHom e` is central in `A` for any central idempotent
`e ∈ Subring.center R`. -/
theorem IsSigmaDeltaCompatible.commute_toRingHom_of_isIdempotentElem
    {E : SkewPBWExtension R A n} (hE : E.IsSigmaDeltaCompatible) {e : R}
    (he : IsIdempotentElem e) (hcent : e ∈ Subring.center R) (f : A) :
    Commute (E.toRingHom e) f := by
  rw [← E.sum_monomial_eq f, Finsupp.sum]
  refine Commute.sum_right _ _ _ fun α _ ↦ ?_
  have hscalar : Commute (E.toRingHom e) (E.toRingHom (E.coeff f α)) := by
    rw [commute_iff_eq, ← map_mul, ← map_mul, (Subring.mem_center_iff.mp hcent (E.coeff f α)).symm]
  exact hscalar.mul_right (hE.commute_monomial_toRingHom_of_isIdempotentElem he α)

/-- Under `(Σ, Δ)`-compatibility over an abelian ring `R`, `E.toRingHom e` is central in `A` for
every idempotent `e : R`. -/
theorem IsSigmaDeltaCompatible.commute_toRingHom_of_isIdempotentCentral
    {E : SkewPBWExtension R A n} (hE : E.IsSigmaDeltaCompatible) [Ring.IsIdempotentCentral R]
    {e : R} (he : IsIdempotentElem e) (f : A) : Commute (E.toRingHom e) f :=
  hE.commute_toRingHom_of_isIdempotentElem he (Ring.IsIdempotentCentral.mem_subring_center he) f

private noncomputable def truncPow {n : ℕ} (γ : Fin n → ℕ) (k : Fin n) (m : ℕ) : Fin n → ℕ :=
  fun l ↦ if l.val < k.val then γ l else if l = k then m else 0

private theorem monomial_truncPow (E : SkewPBWExtension R A n) (γ : Fin n → ℕ) (k : Fin n)
    (m : ℕ) :
    E.monomial (truncPow γ k m) = E.monomialPrefix γ k.val * E.var k ^ m := by
  rw [E.monomial_eq_prefix_mul_pow_mul_suffix (truncPow γ k m) k]
  have hpre : E.monomialPrefix (truncPow γ k m) k.val = E.monomialPrefix γ k.val := by
    rw [monomialPrefix_def, monomialPrefix_def]
    congr 1
    refine List.map_congr_left fun l hl ↦ ?_
    rw [List.mem_take_iff_getElem] at hl
    rcases hl with ⟨t, ht, rfl⟩
    simp [List.getElem_finRange, truncPow, lt_of_lt_of_le ht (min_le_left _ _)]
  have hsuf : E.monomialSuffix (truncPow γ k m) (k.val + 1) = 1 := by
    rw [monomialSuffix_def]
    refine prod_map_eq_one_of_forall _ _ fun l hl ↦ ?_
    rw [List.mem_drop_iff_getElem] at hl
    rcases hl with ⟨t, ht, rfl⟩
    simp only [List.length_finRange] at ht
    have hnlt : ¬ ((⟨k.val + 1 + t, by omega⟩ : Fin n).val < k.val) := by
      simp
      omega
    have hne : (⟨k.val + 1 + t, by omega⟩ : Fin n) ≠ k :=
      Fin.ne_of_gt (Fin.mk_lt_mk.mpr (by omega))
    simp [List.getElem_finRange, truncPow, hnlt, hne]
  have hk : truncPow γ k m k = m := by simp [truncPow]
  rw [hpre, hsuf, hk, mul_one]

omit [Ring R] [Ring A] in
private theorem totalDeg_truncPow_lt {n : ℕ} (γ : Fin n → ℕ) (k : Fin n) {m : ℕ}
    (hm : m < γ k) : totalDeg (truncPow γ k m) < totalDeg γ := by
  rw [totalDeg_def, totalDeg_def]
  refine Finset.sum_lt_sum (fun l _ ↦ ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · dsimp only [truncPow]
    split_ifs with h1 h2 <;> [exact le_rfl; exact (h2 ▸ hm).le; exact Nat.zero_le _]
  · simp [truncPow, hm]

/-- **Word-Annihilation Permanence under `(Σ, Δ)`-Compatibility**: `a * b = 0` in `R` implies
`E.toRingHom a * E.monomial α * E.toRingHom b * E.monomial β = 0`. -/
theorem IsSigmaDeltaCompatible.word_mul_eq_zero {E : SkewPBWExtension R A n}
    (hE : E.IsSigmaDeltaCompatible) {a b : R} (hab : a * b = 0) (α β : Fin n → ℕ) :
    E.toRingHom a * E.monomial α * E.toRingHom b * E.monomial β = 0 := by
  have hleft : ∀ (d : ℕ) (γ : Fin n → ℕ), totalDeg γ ≤ d → ∀ s : R, a * s = 0 →
      E.toRingHom a * E.monomial γ * E.toRingHom s = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro γ hγ s has
      rw [mul_assoc, E.monomial_mul_toRingHom_eq γ s, mul_add]
      have hlead : E.toRingHom a * (E.toRingHom (E.sigmaPow γ s) * E.monomial γ) = 0 := by
        rw [← mul_assoc, ← map_mul, hE.mul_sigmaPow_eq_zero has γ, map_zero, zero_mul]
      rw [hlead, add_zero, Finset.mul_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [skewDiffPoly_def, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hjlt : j.val < γ k := j.isLt
      have hdeg_lt : totalDeg (truncPow γ k (γ k - 1 - j.val)) < d :=
        (totalDeg_truncPow_lt γ k (by omega)).trans_le hγ
      have has_tail : a * E.sigmaTail γ (k.val + 1) s = 0 := by
        rw [E.sigmaTail_def]
        exact (E.mul_foldr_sigma_eq_zero_iff
          (fun x y i ↦ (E.isSigmaCompatible_iff_forall_index).mp hE.1 x y i) γ
          ((List.finRange n).drop (k.val + 1)) a s).mpr has
      have has_iter : a * (E.sigma k)^[j.val] (E.sigmaTail γ (k.val + 1) s) = 0 := by
        simpa [E.sigmaPow_single k j.val] using hE.mul_sigmaPow_eq_zero has_tail (Pi.single k j.val)
      have has_delta : a * E.delta k ((E.sigma k)^[j.val] (E.sigmaTail γ (k.val + 1) s)) = 0 := by
        simpa [E.deltaPow_single k 1] using hE.2 a _ (Pi.single k 1) has_iter
      have hrec := ih (totalDeg (truncPow γ k (γ k - 1 - j.val))) hdeg_lt
        (truncPow γ k (γ k - 1 - j.val)) le_rfl _ has_delta
      rw [monomial_truncPow] at hrec
      calc
        E.toRingHom a * (E.monomialPrefix γ k.val * (E.var k ^ (γ k - 1 - j.val) *
              E.toRingHom (E.delta k ((E.sigma k)^[j.val] (E.sigmaTail γ (k.val + 1) s))) *
              E.var k ^ j.val) * E.monomialSuffix γ (k.val + 1))
            = (E.toRingHom a * (E.monomialPrefix γ k.val * E.var k ^ (γ k - 1 - j.val)) *
                E.toRingHom (E.delta k ((E.sigma k)^[j.val] (E.sigmaTail γ (k.val + 1) s)))) *
                (E.var k ^ j.val * E.monomialSuffix γ (k.val + 1)) := by simp only [mul_assoc]
        _ = 0 := by rw [hrec, zero_mul]
  rw [hleft (totalDeg α) α le_rfl b hab, zero_mul]

/-- **Reyes–Suárez (2018) Proposition 3.4(1)**: if `E` is `Σ`-rigid, then `R` is reduced. -/
theorem IsSigmaRigid.isReduced {E : SkewPBWExtension R A n} (hE : E.IsSigmaRigid) :
    IsReduced R := by
  refine ⟨fun a ⟨m, hm⟩ ↦ ?_⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · have h01 : (1 : R) = 0 := by simpa using hm
      calc a = a * 1 := (mul_one a).symm
        _ = 0 := by rw [h01, mul_zero]
    · simpa using hm
    · have hpow : a ^ (m + 1) * a ^ (m + 1) = 0 := by
        rw [← pow_add, show m + 1 + (m + 1) = m + 2 + m by omega, pow_add, hm, zero_mul]
      exact ih (m + 1) (Nat.lt_succ_self _)
        (hE (a ^ (m + 1)) 0 (by simpa [E.sigmaPow_zero] using hpow))

private theorem reduced_mul_comm_zero {B : Type*} [Ring B] [IsReduced B] {x y : B}
    (h : x * y = 0) : y * x = 0 :=
  IsReduced.eq_zero (y * x) ⟨2, by rw [sq, mul_assoc, ← mul_assoc x y x, h, zero_mul, mul_zero]⟩

private theorem reduced_sandwich_eq_zero {B : Type*} [Ring B] [IsReduced B] {x y z : B}
    (h : z * x = 0) : x * y * z = 0 := by
  refine IsReduced.eq_zero (x * y * z) ⟨2, ?_⟩
  calc
    (x * y * z) ^ 2 = x * y * (z * x) * y * z := by simp only [sq, mul_assoc]
    _ = 0 := by rw [h, mul_zero, zero_mul, zero_mul]

/-- **Reyes–Suárez (2018) Proposition 3.4(2)**: every `Σ`-rigid SPBW extension is
`(Σ, Δ)`-compatible. -/
theorem IsSigmaRigid.toIsSigmaDeltaCompatible {E : SkewPBWExtension R A n} (hE : E.IsSigmaRigid) :
    E.IsSigmaDeltaCompatible := by
  have hred : IsReduced R := hE.isReduced
  have hSigma : E.IsSigmaCompatible :=
    fun a b α ↦ rigid_mul_map_eq_zero_iff (fun x hx ↦ hE x α hx) a b
  refine ⟨hSigma, (E.isDeltaCompatible_iff_forall_index).mpr fun x y i hxy ↦ ?_⟩
  have hyx : y * x = 0 := reduced_mul_comm_zero hxy
  have hmul : E.sigma i y * E.delta i x + E.delta i y * x = 0 := by
    rw [← E.delta_mul i y x, hyx, map_zero]
  have hxsy : x * E.sigma i y = 0 := by
    simpa [E.sigmaPow_single i 1] using (hSigma x y (Pi.single i 1)).mpr hxy
  have hxyx : x * E.delta i y * x = 0 := by
    have h1 := congr_arg (fun z ↦ x * z) hmul
    rw [mul_add, ← mul_assoc, hxsy, zero_mul, zero_add, ← mul_assoc, mul_zero] at h1
    exact h1
  have hsq : (E.delta i y * x) ^ 2 = 0 := by
    rw [sq, mul_assoc (E.delta i y), ← mul_assoc x (E.delta i y) x, hxyx, mul_zero]
  exact reduced_mul_comm_zero (IsReduced.eq_zero _ ⟨2, hsq⟩)

private theorem reduced_cancel_left_inv_middle {B : Type*} [Ring B] [IsReduced B]
    {a b c c' : B} (hc : c' * c = 1) (h : (a * b) * c * a = 0) : a * b = 0 := by
  have hcc' : c * c' = 1 := by
    have h1 : (1 - c * c') * c = 0 := by rw [sub_mul, one_mul, mul_assoc, hc, mul_one, sub_self]
    have hcc : c = c * (c * c') :=
      sub_eq_zero.mp (by simpa [mul_sub, mul_one] using reduced_mul_comm_zero h1)
    calc
      c * c' = (c' * c) * (c * c') := by rw [hc, one_mul]
      _ = c' * (c * (c * c')) := by simp only [mul_assoc]
      _ = 1 := by rw [← hcc, hc]
  have h2 : a * (a * b) = 0 := by
    rw [← mul_one (a * (a * b)), ← hcc', ← mul_assoc (a * (a * b)), mul_assoc a (a * b) c,
      reduced_mul_comm_zero h, zero_mul]
  exact IsReduced.eq_zero (a * b) ⟨2, by rw [sq, ← mul_assoc, reduced_mul_comm_zero h2, zero_mul]⟩

private theorem sa1_coeff_sum_eq_zero (E : SkewPBWExtension R A n)
    (hsdc : E.IsSigmaDeltaCompatible) {f g : A} (hfg : f * g = 0) (γ : Fin n → ℕ)
    (hgt : ∀ α β : Fin n → ℕ, grLexLT γ (α + β) → E.coeff f α * E.coeff g β = 0) :
    ∑ α' ∈ (E.coeff f).support, ∑ β' ∈ (E.coeff g).support,
      (if α' + β' = γ then
        E.coeff f α' * E.sigmaPow α' (E.coeff g β') * E.monomialMulLeadCoeff α' β'
      else 0) = 0 := by
  have hfg_exp : (∑ α' ∈ (E.coeff f).support, ∑ β' ∈ (E.coeff g).support,
      E.toRingHom (E.coeff f α') * E.monomial α' * E.toRingHom (E.coeff g β') *
        E.monomial β') = 0 := by
    have hf_eq := (E.sum_monomial_eq f).symm
    have hg_eq := (E.sum_monomial_eq g).symm
    rw [Finsupp.sum] at hf_eq hg_eq
    calc
      (∑ α' ∈ (E.coeff f).support, ∑ β' ∈ (E.coeff g).support,
          E.toRingHom (E.coeff f α') * E.monomial α' * E.toRingHom (E.coeff g β') *
            E.monomial β')
          = (∑ α' ∈ (E.coeff f).support, E.toRingHom (E.coeff f α') * E.monomial α') *
              (∑ β' ∈ (E.coeff g).support, E.toRingHom (E.coeff g β') * E.monomial β') := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun α' _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun β' _ ↦ by simp only [mul_assoc]
      _ = f * g := by rw [← hf_eq, ← hg_eq]
      _ = 0 := hfg
  let ev : A →+ R :=
    { toFun := fun x ↦ E.coeff x γ, map_zero' := by simp, map_add' := fun x y ↦ by simp }
  have hev := congr_arg ev hfg_exp
  rw [map_zero, map_sum] at hev
  simp_rw [map_sum] at hev
  refine (Finset.sum_congr rfl fun α' _ ↦ Finset.sum_congr rfl fun β' _ ↦ ?_).trans hev
  rcases grLexLT_trichotomous γ (α' + β') with hlt | heq | hlt
  · have hne : α' + β' ≠ γ := fun h ↦ grLexLT_irrefl γ (h ▸ hlt)
    simp only [hne, ↓reduceIte]
    change 0 = E.coeff (E.toRingHom (E.coeff f α') * E.monomial α' *
      E.toRingHom (E.coeff g β') * E.monomial β') γ
    rw [hsdc.word_mul_eq_zero (hgt α' β' hlt), coeff_zero, zero_apply]
  · exact (E.coeff_four_mul_of_le (E.coeff f α') (E.coeff g β') (by rw [← heq])).symm
  · exact (E.coeff_four_mul_of_le (E.coeff f α') (E.coeff g β') (totalDeg_le_of_grLexLT hlt)).symm

private theorem sa1_inner_step (E : SkewPBWExtension R A n) [IsReduced R]
    (hsdc : E.IsSigmaDeltaCompatible) {f g : A} (γ : Fin n → ℕ)
    (hgt : ∀ α β : Fin n → ℕ, grLexLT γ (α + β) → E.coeff f α * E.coeff g β = 0)
    (heq_sum : ∑ α' ∈ (E.coeff f).support, ∑ β' ∈ (E.coeff g).support,
      (if α' + β' = γ then
        E.coeff f α' * E.sigmaPow α' (E.coeff g β') * E.monomialMulLeadCoeff α' β'
      else 0) = 0)
    (α : Fin n → ℕ)
    (ihα : ∀ α' : Fin n → ℕ, grLexLT α α' →
      ∀ β : Fin n → ℕ, α' + β = γ → E.coeff f α' * E.coeff g β = 0)
    (β : Fin n → ℕ) (hsum : α + β = γ) : E.coeff f α * E.coeff g β = 0 := by
  by_cases hαs : α ∈ (E.coeff f).support
  · by_cases hβs : β ∈ (E.coeff g).support
    · have hmul_eq := congr_arg (fun z ↦ z * E.coeff f α) heq_sum
      rw [zero_mul, Finset.sum_mul] at hmul_eq
      simp_rw [Finset.sum_mul] at hmul_eq
      rw [Finset.sum_eq_single α _ (fun hnot ↦ absurd hαs hnot),
        Finset.sum_eq_single β _ (fun hnot ↦ absurd hβs hnot)] at hmul_eq
      · simp only [hsum, ↓reduceIte] at hmul_eq
        rcases E.exists_left_inv_monomialMulLeadCoeff α β with ⟨c', hc'⟩
        exact (hsdc.1 (E.coeff f α) (E.coeff g β) α).mp (reduced_cancel_left_inv_middle hc' hmul_eq)
      · intro β' _ hβ'ne
        by_cases hsum' : α + β' = γ
        · exfalso
          apply hβ'ne
          ext i
          exact Nat.add_left_cancel (congr_fun (hsum'.trans hsum.symm) i)
        · simp [hsum']
      · intro α' _ hα'ne
        refine Finset.sum_eq_zero fun β' _ ↦ ?_
        by_cases hsum' : α' + β' = γ
        · simp only [hsum', ↓reduceIte]
          rcases grLexLT_trichotomous α' α with hlt | heq | hlt
          · have hgt' : grLexLT γ (α + β') := hsum' ▸ grLexLT_add_right hlt β'
            have hsw :
                E.sigmaPow α' (E.coeff g β') * E.monomialMulLeadCoeff α' β' *
                  E.coeff f α = 0 :=
              reduced_sandwich_eq_zero (hsdc.mul_sigmaPow_eq_zero (hgt α β' hgt') α')
            rw [mul_assoc (E.coeff f α'), mul_assoc (E.coeff f α'), hsw, mul_zero]
          · exact absurd heq hα'ne
          · have h0 : E.coeff f α' * E.sigmaPow α' (E.coeff g β') = 0 :=
              hsdc.mul_sigmaPow_eq_zero (ihα α' hlt β' hsum') α'
            rw [h0, zero_mul, zero_mul]
        · simp [hsum']
    · simp only [Finsupp.mem_support_iff, not_not] at hβs
      rw [hβs, mul_zero]
  · simp only [Finsupp.mem_support_iff, not_not] at hαs
    rw [hαs, zero_mul]

/-- **Reyes–Suárez (2018) Theorem 4.3**: every `Σ`-rigid SPBW extension satisfies `(SA1)`. -/
theorem IsSigmaRigid.isSA1 {E : SkewPBWExtension R A n} (hE : E.IsSigmaRigid) : E.IsSA1 := by
  have hred : IsReduced R := hE.isReduced
  have hsdc : E.IsSigmaDeltaCompatible := hE.toIsSigmaDeltaCompatible
  intro f g hfg
  let D : ℕ := E.degree f + E.degree g
  let Box := {γ : Fin n → ℕ // totalDeg γ ≤ D}
  have hfin : Finite Box := by
    refine Finite.of_injective (fun (γ : Box) (i : Fin n) ↦
      (⟨γ.val i, Nat.lt_succ_of_le (Nat.le_trans (by
        rw [totalDeg_def]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) γ.property)⟩ :
          Fin (D + 1))) ?_
    intro x y hxy
    ext i
    exact Fin.val_eq_of_eq (congr_fun hxy i)
  let rel : Box → Box → Prop := fun x y ↦ grLexLT y.val x.val
  have hwf : WellFounded rel := @Finite.wellFounded_of_trans_of_irrefl Box hfin rel
    ⟨fun _ _ _ h1 h2 ↦ grLexLT_trans h2 h1⟩ ⟨fun x ↦ grLexLT_irrefl x.val⟩
  have hout : ∀ α β : Fin n → ℕ, D < totalDeg (α + β) → E.coeff f α * E.coeff g β = 0 := by
    intro α β hlt
    rw [totalDeg_add] at hlt
    by_cases hf : E.degree f < totalDeg α
    · rw [E.coeff_eq_zero_of_degree_lt hf, zero_mul]
    · rw [E.coeff_eq_zero_of_degree_lt (by omega : E.degree g < totalDeg β), mul_zero]
  have hbox : ∀ γ : Box, ∀ α β : Fin n → ℕ, α + β = γ.val → E.coeff f α * E.coeff g β = 0 := by
    intro γ
    induction γ using hwf.induction with
    | h γ ihγ =>
      have hgt : ∀ α β : Fin n → ℕ, grLexLT γ.val (α + β) → E.coeff f α * E.coeff g β = 0 := by
        intro α β hlt
        by_cases hle : totalDeg (α + β) ≤ D
        · exact ihγ ⟨α + β, hle⟩ hlt α β rfl
        · exact hout α β (lt_of_not_ge hle)
      have heq_sum := E.sa1_coeff_sum_eq_zero hsdc hfg γ.val hgt
      have hinner : ∀ α : Box, ∀ β : Fin n → ℕ, α.val + β = γ.val →
          E.coeff f α.val * E.coeff g β = 0 := by
        intro α
        induction α using hwf.induction with
        | h α ihα =>
          intro β hsum
          exact E.sa1_inner_step hsdc γ.val hgt heq_sum α.val
            (fun α' hlt β' hsum' ↦ ihα ⟨α', by
              have : totalDeg α' + totalDeg β' = totalDeg γ.val := by rw [← totalDeg_add, hsum']
              omega⟩ hlt β' hsum') β hsum
      intro α β hsum
      exact hinner ⟨α, by
        have : totalDeg α + totalDeg β = totalDeg γ.val := by rw [← totalDeg_add, hsum]
        omega⟩ β hsum
  intro α β
  by_cases hle : totalDeg (α + β) ≤ D
  · exact hbox ⟨α + β, hle⟩ α β rfl
  · exact hout α β (lt_of_not_ge hle)

/-- Under `(SA1)` over an abelian ring `R`, every idempotent of `A` lies in `E.toRingHom`. -/
theorem IsSA1.isIdempotentElem_eq_toRingHom {E : SkewPBWExtension R A n} (hSA1 : E.IsSA1)
    [Ring.IsIdempotentCentral R] {f : A} (hf : IsIdempotentElem f) :
    f = E.toRingHom (E.coeff f 0) := by
  have hprod := hSA1 f (1 - f) hf.mul_one_sub_self
  let e : R := E.coeff f 0
  have he : IsIdempotentElem e := by
    have h00 := hprod 0 0
    simp only [coeff_sub, coeff_one, sub_apply, Finsupp.single_eq_same] at h00
    rw [IsIdempotentElem, ← sub_eq_zero]
    exact neg_inj.mp (by simpa using (by simpa [e, mul_sub, mul_one] using h00 : e - e * e = 0))
  refine E.ext_coeff fun α ↦ ?_
  by_cases hα : α = 0
  · subst hα; simp
  simp only [coeff_toRingHom, Finsupp.single_eq_of_ne hα]
  have hα0 := hprod α 0
  have h0α := hprod 0 α
  simp only [coeff_sub, coeff_one, sub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hα, zero_sub, mul_neg, neg_eq_zero] at hα0 h0α
  have hae : E.coeff f α = E.coeff f α * e := by
    rw [mul_sub, mul_one, sub_eq_zero] at hα0
    exact hα0
  rw [hae, (Ring.IsIdempotentCentral.commute_of_isIdempotentElem he (E.coeff f α)).symm.eq, h0α]

/-- **Chacón–Higuera–Reyes (2023) Corollary 3.9**: if `E` is `(Σ, Δ)`-compatible and `(SA1)`
over an abelian ring `R`, then `A` is abelian (`Ring.IsIdempotentCentral A`). -/
theorem IsSigmaDeltaCompatible.isIdempotentCentral_of_isSA1 {E : SkewPBWExtension R A n}
    (hE : E.IsSigmaDeltaCompatible) (hSA1 : E.IsSA1) [Ring.IsIdempotentCentral R] :
    Ring.IsIdempotentCentral A := by
  refine ⟨fun {f} hf ↦ Subsemiring.mem_center_iff.mpr fun g ↦ ?_⟩
  have hf_eq : f = E.toRingHom (E.coeff f 0) := hSA1.isIdempotentElem_eq_toRingHom hf
  have he : IsIdempotentElem (E.coeff f 0) := by
    rw [IsIdempotentElem, ← E.injective_toRingHom.eq_iff, map_mul, ← hf_eq, hf.eq]
  rw [hf_eq]
  exact (hE.commute_toRingHom_of_isIdempotentCentral he g).symm.eq

/-- If `E` is `Σ`-rigid over an abelian ring `R`, then `A` is abelian. -/
theorem IsSigmaRigid.isIdempotentCentral {E : SkewPBWExtension R A n} (hE : E.IsSigmaRigid)
    [Ring.IsIdempotentCentral R] : Ring.IsIdempotentCentral A :=
  hE.toIsSigmaDeltaCompatible.isIdempotentCentral_of_isSA1 hE.isSA1

end CompatibilityRigidityAndSA1

section Witnesses

/-- Formal differentiation on `Polynomial ℚ` as a `ℚ`-linear skew derivation for `id`. -/
noncomputable def weylDerivation : TauCeti.SigmaDerivation (AlgHom.id ℚ (Polynomial ℚ)) where
  toLinearMap := Polynomial.derivative
  leibniz' p q := by simp [Polynomial.derivative_mul, add_comm]
  map_one' := Polynomial.derivative_one

/-- The first Weyl algebra `A₁(ℚ) = ℚ[X][Y; id, d/dX]`. -/
abbrev WeylAlgebra : Type := TauCeti.OreExtension (AlgHom.id ℚ (Polynomial ℚ)) weylDerivation

/-- The canonical 1-variable skew PBW extension structure on `A₁(ℚ)`. -/
noncomputable def weylSPBW : SkewPBWExtension (Polynomial ℚ) WeylAlgebra 1 :=
  SkewPBWExtension.ofOreExtension (AlgHom.id ℚ (Polynomial ℚ))
    (Function.injective_id : Function.Injective (AlgHom.id ℚ (Polynomial ℚ))) weylDerivation

/-- `weylSPBW` is of derivation type (`σ₀ = id`). -/
theorem weylSPBW_isDerivationType : weylSPBW.IsDerivationType := by
  rw [isDerivationType_iff]
  intro i p
  rw [weylSPBW, ofOreExtension_sigma (AlgHom.id ℚ (Polynomial ℚ))
    (Function.injective_id : Function.Injective (AlgHom.id ℚ (Polynomial ℚ))) weylDerivation i]
  rfl

/-- `weylSPBW` is bijective. -/
theorem weylSPBW_isBijective : weylSPBW.IsBijective :=
  (ofOreExtension_isBijective_iff (AlgHom.id ℚ (Polynomial ℚ))
    (Function.injective_id : Function.Injective (AlgHom.id ℚ (Polynomial ℚ)))
    weylDerivation).mpr Function.bijective_id

/-- `weylSPBW` is `Σ`-rigid. -/
theorem weylSPBW_isSigmaRigid : weylSPBW.IsSigmaRigid := by
  rw [isSigmaRigid_iff]
  intro p α hp
  have hfix : weylSPBW.sigmaPow α p = p := by
    rw [sigmaPow_def]
    induction List.finRange 1 with
    | nil => rfl
    | cons i xs ih =>
      rw [List.foldr_cons, RingHom.comp_apply, ih, RingHom.coe_pow]
      have hid : ∀ k : ℕ, (weylSPBW.sigma i)^[k] p = p := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ihk =>
          rw [Function.iterate_succ_apply',
            (isDerivationType_iff weylSPBW).mp weylSPBW_isDerivationType i _, ihk]
      exact hid (α i)
  rw [hfix, mul_self_eq_zero] at hp
  exact hp

/-- `weylSPBW` is `(Σ, Δ)`-compatible. -/
theorem weylSPBW_isSigmaDeltaCompatible : weylSPBW.IsSigmaDeltaCompatible :=
  weylSPBW_isSigmaRigid.toIsSigmaDeltaCompatible

/-- `weylSPBW` satisfies condition `(SA1)`. -/
theorem weylSPBW_isSA1 : weylSPBW.IsSA1 := weylSPBW_isSigmaRigid.isSA1

/-- The first Weyl algebra `A₁(ℚ)` is abelian (`Ring.IsIdempotentCentral WeylAlgebra`). -/
theorem weylAlgebra_isIdempotentCentral : Ring.IsIdempotentCentral WeylAlgebra :=
  weylSPBW_isSigmaRigid.isIdempotentCentral

/-- The first Weyl algebra `A₁(ℚ)` is genuinely noncommutative: `Y * C X ≠ C X * Y`. -/
theorem weylAlgebra_noncommutative :
    TauCeti.OreExtension.X (σ := AlgHom.id ℚ (Polynomial ℚ)) (δ := weylDerivation) *
        TauCeti.OreExtension.C Polynomial.X ≠
      TauCeti.OreExtension.C Polynomial.X *
        TauCeti.OreExtension.X (σ := AlgHom.id ℚ (Polynomial ℚ)) (δ := weylDerivation) := by
  intro h
  have hc := congr_arg (fun z : WeylAlgebra ↦ TauCeti.OreExtension.coeff z 0) h
  rw [TauCeti.OreExtension.coeff_X_mul_zero, TauCeti.OreExtension.coeff_C,
    ← pow_one (TauCeti.OreExtension.X (σ := AlgHom.id ℚ (Polynomial ℚ)) (δ := weylDerivation)),
    TauCeti.OreExtension.C_mul_X_pow_eq_monomial, TauCeti.OreExtension.coeff_monomial] at hc
  simp only [↓reduceIte, one_ne_zero] at hc
  have hderiv : weylDerivation Polynomial.X = 1 := Polynomial.derivative_X
  rw [hderiv] at hc
  exact one_ne_zero hc

/-- Sharpness witness for idempotent centrality: over `M₂(ℚ)`, `M₂(ℚ)[X; id, 0]` is
`(Σ, Δ)`-compatible and fixes `E₁₁` under `σ` and `δ`, yet `toRingHom E₁₁` does not commute
with `toRingHom E₁₂`. -/
theorem exists_isSigmaDeltaCompatible_not_commute_idempotent :
    ∃ (E : SkewPBWExtension (Matrix (Fin 2) (Fin 2) ℚ)
        (TauCeti.OreExtension (AlgHom.id ℚ (Matrix (Fin 2) (Fin 2) ℚ)) 0) 1)
      (e : Matrix (Fin 2) (Fin 2) ℚ)
      (f : TauCeti.OreExtension (AlgHom.id ℚ (Matrix (Fin 2) (Fin 2) ℚ)) 0),
      E.IsSigmaDeltaCompatible ∧ IsIdempotentElem e ∧ ¬ Commute (E.toRingHom e) f := by
  let hinj : Function.Injective (AlgHom.id ℚ (Matrix (Fin 2) (Fin 2) ℚ)) := Function.injective_id
  let E : SkewPBWExtension (Matrix (Fin 2) (Fin 2) ℚ)
      (TauCeti.OreExtension (AlgHom.id ℚ (Matrix (Fin 2) (Fin 2) ℚ)) 0) 1 :=
    SkewPBWExtension.ofOreExtension (AlgHom.id ℚ (Matrix (Fin 2) (Fin 2) ℚ)) hinj 0
  let e : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0
  let g : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hsdc : E.IsSigmaDeltaCompatible := by
    refine ⟨(E.isSigmaCompatible_iff_forall_index).mpr fun a b i ↦ ?_,
      (E.isDeltaCompatible_iff_forall_index).mpr fun a b i hab ↦ ?_⟩
    · rw [ofOreExtension_sigma (AlgHom.id ℚ (Matrix (Fin 2) (Fin 2) ℚ)) hinj 0 i]
      rfl
    · rw [ofOreExtension_delta (AlgHom.id ℚ (Matrix (Fin 2) (Fin 2) ℚ)) hinj 0 i]
      simp
  have he : IsIdempotentElem e := by
    rw [IsIdempotentElem]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e, Matrix.mul_apply]
  refine ⟨E, e, E.toRingHom g, hsdc, he, fun hcomm ↦ ?_⟩
  have hmul : e * g = g * e := E.injective_toRingHom (by simpa [← map_mul] using hcomm.eq)
  have h01 := congr_fun (congr_fun hmul 0) 1
  simp [e, g, Matrix.mul_apply] at h01

end Witnesses

end SkewPBWExtension
