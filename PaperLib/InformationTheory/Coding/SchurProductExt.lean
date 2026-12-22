module

public import PaperLib.InformationTheory.Coding.Hull

import Mathlib.Algebra.Algebra.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import PaperLib.InformationTheory.Coding.StarProduct

/-!
# Schur Products, Schur Squares, and Schur Conductors of Linear Codes

Componentwise Schur products `Submodule.schurProduct` (definitional alias of `C * D` under
`open scoped Pointwise`), Schur squares `Submodule.schurSquare` (`C ^ 2`), and Schur conductors
`Submodule.schurConductor` (`D / C`) for linear codes `C, D ≤ (ι → R)` over a commutative
semiring `R`: algebraic laws, residuation `schurProduct A C ≤ D ↔ A ≤ schurConductor C D`,
Euclidean duality, equivariance under `Submodule.unitDiagScale`, `LinearEquiv.funCongrLeft`,
`TauCeti.monomialEquiv`, `TauCeti.puncture`, `TauCeti.punctureAt`, `TauCeti.shorten`, and
`TauCeti.reindex`, plus finite-field witnesses over `ZMod 5` and `ZMod 2`.

## References

* Artyom Kuninets, Ekaterina Malygina, Evgeniy Melnichuk, *A Polynomial-Time Attack on the
  McEliece Cryptosystem on Elliptic Codes with Arbitrary Divisors*, arXiv:2609.17732 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Submodule

open scoped Pointwise

/-! ### 1. Schur product, Schur square, and Schur conductor -/

section BasicOperations

variable {R ι : Type*} [CommSemiring R]

/-- The *Schur product* of linear codes `C, D ≤ (ι → R)`, defined as the canonical Pointwise
submodule product `C * D` in `ι → R`. -/
def schurProduct (C D : Submodule R (ι → R)) : Submodule R (ι → R) := C * D

/-- Identification of `Submodule.schurProduct` with Pointwise submodule multiplication `C * D`. -/
theorem schurProduct_eq_mul (C D : Submodule R (ι → R)) : schurProduct C D = C * D := by
  rw [schurProduct]

/-- Span characterization of `Submodule.schurProduct`. -/
theorem schurProduct_def (C D : Submodule R (ι → R)) :
    schurProduct C D = Submodule.span R {w : ι → R | ∃ c ∈ C, ∃ d ∈ D, c * d = w} := by
  rw [schurProduct_eq_mul, mul_eq_span_pointwise]
  congr 1; ext w; simp [eq_comm]

@[simp, grind =] theorem mem_schurProduct {C D : Submodule R (ι → R)} {x : ι → R} :
    x ∈ schurProduct C D ↔
      x ∈ Submodule.span R {w : ι → R | ∃ c ∈ C, ∃ d ∈ D, c * d = w} := by
  rw [schurProduct_def]

theorem mul_mem_schurProduct {C D : Submodule R (ι → R)} {c d : ι → R}
    (hc : c ∈ C) (hd : d ∈ D) : c * d ∈ schurProduct C D :=
  Submodule.mul_mem_mul hc hd

/-- `schurProduct C D ≤ E` iff `c * d ∈ E` for all `c ∈ C` and `d ∈ D`. -/
theorem schurProduct_le_iff {C D E : Submodule R (ι → R)} :
    schurProduct C D ≤ E ↔ ∀ c ∈ C, ∀ d ∈ D, c * d ∈ E :=
  Submodule.mul_le

/-- Induction principle for elements of `schurProduct C D`. -/
theorem schurProduct_induction {C D : Submodule R (ι → R)}
    {p : ∀ x : ι → R, x ∈ schurProduct C D → Prop}
    (mul : ∀ (c) (hc : c ∈ C) (d) (hd : d ∈ D), p (c * d) (mul_mem_schurProduct hc hd))
    (zero : p 0 (zero_mem _)) (add : ∀ x y hx hy, p x hx → p y hy → p (x + y) (add_mem hx hy))
    (smul : ∀ (r : R) x hx, p x hx → p (r • x) (smul_mem _ r hx))
    {x : ι → R} (hx : x ∈ schurProduct C D) : p x hx := by
  refine Submodule.span_induction (p := fun z hz ↦ p z (mem_schurProduct.mpr hz))
    ?_ zero (fun a b ha hb ↦ add a b (mem_schurProduct.mpr ha) (mem_schurProduct.mpr hb))
    (fun r a ha ↦ smul r a (mem_schurProduct.mpr ha)) (mem_schurProduct.mp hx)
  rintro _ ⟨c, hc, d, hd, rfl⟩; exact mul c hc d hd

/-- The Schur product is commutative. -/
theorem schurProduct_comm (C D : Submodule R (ι → R)) : schurProduct C D = schurProduct D C :=
  mul_comm C D

/-- The Schur product is associative. -/
theorem schurProduct_assoc (C D E : Submodule R (ι → R)) :
    schurProduct (schurProduct C D) E = schurProduct C (schurProduct D E) :=
  mul_assoc C D E

@[gcongr] theorem schurProduct_mono {C₁ C₂ D₁ D₂ : Submodule R (ι → R)}
    (hC : C₁ ≤ C₂) (hD : D₁ ≤ D₂) : schurProduct C₁ D₁ ≤ schurProduct C₂ D₂ :=
  mul_le_mul' hC hD

@[simp] theorem schurProduct_bot (C : Submodule R (ι → R)) : schurProduct C ⊥ = ⊥ :=
  Submodule.mul_bot C

@[simp] theorem schurProduct_left_bot (D : Submodule R (ι → R)) : schurProduct ⊥ D = ⊥ :=
  Submodule.bot_mul D

theorem schurProduct_top_left {D : Submodule R (ι → R)} (h1 : (1 : ι → R) ∈ D) :
    schurProduct ⊤ D = ⊤ :=
  top_le_iff.mp fun x _ ↦ by simpa using mul_mem_schurProduct (mem_top : x ∈ ⊤) h1

@[simp] theorem schurProduct_top_top : schurProduct (⊤ : Submodule R (ι → R)) ⊤ = ⊤ :=
  schurProduct_top_left mem_top

theorem le_schurProduct_self_of_one_mem {C D : Submodule R (ι → R)} (h1 : (1 : ι → R) ∈ D) :
    C ≤ schurProduct C D := fun c hc ↦ by simpa using mul_mem_schurProduct hc h1

theorem schurProduct_sup_left (C₁ C₂ D : Submodule R (ι → R)) :
    schurProduct (C₁ ⊔ C₂) D = schurProduct C₁ D ⊔ schurProduct C₂ D :=
  Submodule.sup_mul C₁ C₂ D

theorem schurProduct_sup_right (C D₁ D₂ : Submodule R (ι → R)) :
    schurProduct C (D₁ ⊔ D₂) = schurProduct C D₁ ⊔ schurProduct C D₂ :=
  Submodule.mul_sup C D₁ D₂

/-- The Schur product of spans equals the span of pairwise products of generators. -/
theorem schurProduct_span_span (s t : Set (ι → R)) :
    schurProduct (Submodule.span R s) (Submodule.span R t) =
      Submodule.span R {w : ι → R | ∃ c ∈ s, ∃ d ∈ t, c * d = w} := by
  rw [schurProduct_eq_mul, Submodule.span_mul_span]; congr 1

@[simp] theorem schurProduct_repetitionCode_left (C : Submodule R (ι → R)) :
    schurProduct (TauCeti.repetitionCode R ι) C = C :=
  Submodule.repetitionCode_mul C

@[simp] theorem schurProduct_repetitionCode_right (C : Submodule R (ι → R)) :
    schurProduct C (TauCeti.repetitionCode R ι) = C :=
  Submodule.mul_repetitionCode C

/-- The *Schur square* of a linear code `C ≤ (ι → R)` is the submodule square `C ^ 2`. -/
def schurSquare (C : Submodule R (ι → R)) : Submodule R (ι → R) := C ^ 2

/-- Identification of `Submodule.schurSquare` with `C ^ 2`. -/
theorem schurSquare_eq_pow (C : Submodule R (ι → R)) : schurSquare C = C ^ 2 := by
  rw [schurSquare]

/-- Definitional unfolding of `Submodule.schurSquare` to `schurProduct C C`. -/
theorem schurSquare_def (C : Submodule R (ι → R)) : schurSquare C = schurProduct C C :=
  pow_two C

@[simp, grind =] theorem mem_schurSquare {C : Submodule R (ι → R)} {x : ι → R} :
    x ∈ schurSquare C ↔ x ∈ schurProduct C C := by rw [schurSquare_def]

theorem mul_mem_schurSquare {C : Submodule R (ι → R)} {c₁ c₂ : ι → R}
    (h₁ : c₁ ∈ C) (h₂ : c₂ ∈ C) : c₁ * c₂ ∈ schurSquare C := by
  rw [schurSquare_def]; exact mul_mem_schurProduct h₁ h₂

@[gcongr] theorem schurSquare_mono {C D : Submodule R (ι → R)} (h : C ≤ D) :
    schurSquare C ≤ schurSquare D := by
  rw [schurSquare_def, schurSquare_def]; exact schurProduct_mono h h

@[simp] theorem schurSquare_bot : schurSquare (⊥ : Submodule R (ι → R)) = ⊥ := by
  rw [schurSquare_def, schurProduct_bot]

@[simp] theorem schurSquare_top : schurSquare (⊤ : Submodule R (ι → R)) = ⊤ := by
  rw [schurSquare_def, schurProduct_top_top]

theorem le_schurSquare_of_one_mem {C : Submodule R (ι → R)} (h1 : (1 : ι → R) ∈ C) :
    C ≤ schurSquare C := by
  rw [schurSquare_def]; exact le_schurProduct_self_of_one_mem h1

theorem schurSquare_span (s : Set (ι → R)) :
    schurSquare (Submodule.span R s) =
      Submodule.span R {w : ι → R | ∃ c ∈ s, ∃ d ∈ s, c * d = w} := by
  rw [schurSquare_def, schurProduct_span_span]

theorem schurSquare_sup (C D : Submodule R (ι → R)) :
    schurSquare (C ⊔ D) = schurSquare C ⊔ schurProduct C D ⊔ schurSquare D := by
  rw [schurSquare_def, schurProduct_sup_left, schurProduct_sup_right, schurProduct_sup_right,
    schurProduct_comm D C, ← schurSquare_def C, ← schurSquare_def D]; ac_rfl

@[simp] theorem schurSquare_repetitionCode :
    schurSquare (TauCeti.repetitionCode R ι) = TauCeti.repetitionCode R ι := by
  rw [schurSquare_def, schurProduct_repetitionCode_left]

/-- The *Schur conductor* of `C` into `D`, defined as the submodule colon `D / C`. -/
def schurConductor (C D : Submodule R (ι → R)) : Submodule R (ι → R) := D / C

/-- Identification of `Submodule.schurConductor` with `D / C`. -/
theorem schurConductor_eq_div (C D : Submodule R (ι → R)) : schurConductor C D = D / C := by
  rw [schurConductor]

/-- Carrier characterization of `Submodule.schurConductor`. -/
theorem schurConductor_def (C D : Submodule R (ι → R)) :
    (schurConductor C D : Set (ι → R)) = {z : ι → R | ∀ c ∈ C, z * c ∈ D} := by
  ext z; simp [schurConductor_eq_div, Submodule.mem_div_iff_forall_mul_mem]

@[simp, grind =] theorem mem_schurConductor {C D : Submodule R (ι → R)} {z : ι → R} :
    z ∈ schurConductor C D ↔ ∀ c ∈ C, z * c ∈ D :=
  Submodule.mem_div_iff_forall_mul_mem

/-- **Residuation adjunction**: `schurProduct A C ≤ D ↔ A ≤ schurConductor C D`. -/
theorem schurProduct_le_iff_le_schurConductor {A C D : Submodule R (ι → R)} :
    schurProduct A C ≤ D ↔ A ≤ schurConductor C D :=
  Submodule.le_div_iff_mul_le.symm

theorem schurProduct_symm_le_iff_le_schurConductor {A C D : Submodule R (ι → R)} :
    schurProduct C A ≤ D ↔ A ≤ schurConductor C D := by
  rw [schurProduct_comm, schurProduct_le_iff_le_schurConductor]

theorem schurProduct_schurConductor_le (C D : Submodule R (ι → R)) :
    schurProduct (schurConductor C D) C ≤ D := schurProduct_le_iff_le_schurConductor.mpr le_rfl

theorem le_schurConductor_schurProduct (C D : Submodule R (ι → R)) :
    C ≤ schurConductor D (schurProduct C D) := schurProduct_le_iff_le_schurConductor.mp le_rfl

@[gcongr] theorem schurConductor_mono {C₁ C₂ D₁ D₂ : Submodule R (ι → R)}
    (hC : C₂ ≤ C₁) (hD : D₁ ≤ D₂) : schurConductor C₁ D₁ ≤ schurConductor C₂ D₂ :=
  fun _ hz c hc ↦ hD (hz c (hC hc))

theorem schurConductor_antitone_left {C₁ C₂ : Submodule R (ι → R)} (D : Submodule R (ι → R))
    (hC : C₁ ≤ C₂) : schurConductor C₂ D ≤ schurConductor C₁ D := schurConductor_mono hC le_rfl

@[simp] theorem schurConductor_top (C : Submodule R (ι → R)) : schurConductor C ⊤ = ⊤ :=
  top_le_iff.mp fun _ _ _ _ ↦ mem_top

@[simp] theorem schurConductor_bot_left (D : Submodule R (ι → R)) : schurConductor ⊥ D = ⊤ :=
  top_le_iff.mp fun _ _ c hc ↦ by simp [(Submodule.mem_bot R).mp hc]

theorem schurConductor_inf_right (C D₁ D₂ : Submodule R (ι → R)) :
    schurConductor C (D₁ ⊓ D₂) = schurConductor C D₁ ⊓ schurConductor C D₂ := by
  ext z; exact ⟨fun h ↦ ⟨fun c hc ↦ (h c hc).1, fun c hc ↦ (h c hc).2⟩,
    fun ⟨h₁, h₂⟩ c hc ↦ ⟨h₁ c hc, h₂ c hc⟩⟩

theorem schurConductor_sup_left (C₁ C₂ D : Submodule R (ι → R)) :
    schurConductor (C₁ ⊔ C₂) D = schurConductor C₁ D ⊓ schurConductor C₂ D := by
  refine le_antisymm (le_inf (schurConductor_antitone_left D le_sup_left)
    (schurConductor_antitone_left D le_sup_right)) fun z hz c hc ↦ ?_
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_sup.mp hc
  rw [mul_add]; exact D.add_mem (hz.1 c₁ hc₁) (hz.2 c₂ hc₂)

theorem one_mem_schurConductor_iff {C D : Submodule R (ι → R)} :
    (1 : ι → R) ∈ schurConductor C D ↔ C ≤ D :=
  ⟨fun h c hc ↦ by simpa using h c hc, fun h c hc ↦ by simpa using h hc⟩

@[simp] theorem schurConductor_repetitionCode_left (D : Submodule R (ι → R)) :
    schurConductor (TauCeti.repetitionCode R ι) D = D := by
  ext z; rw [mem_schurConductor]; constructor
  · intro h; simpa using h 1 ((TauCeti.mem_repetitionCode R ι).mpr ⟨1, rfl⟩)
  · rintro hz _ hc; obtain ⟨a, rfl⟩ := (TauCeti.mem_repetitionCode R ι).mp hc
    rw [show z * Function.const ι a = a • z by ext i; exact mul_comm _ a]; exact D.smul_mem a hz

end BasicOperations

/-! ### 2. Euclidean duality theorems -/

section Duality

variable {R F ι : Type*} [CommSemiring R] [Field F] [Fintype ι]

/-- Over a finite coordinate set, `schurConductor C D.euclideanDual` equals
`(schurProduct C D).euclideanDual`. -/
theorem schurConductor_euclideanDual (C D : Submodule R (ι → R)) :
    schurConductor C D.euclideanDual = (schurProduct C D).euclideanDual := by
  rw [schurConductor_eq_div, schurProduct_eq_mul, mul_comm C D, ← euclideanDual_mul_eq_div,
    mul_comm D C]

/-- Over a field and finite coordinate set, `schurConductor C D` equals
`(schurProduct C D.euclideanDual).euclideanDual`. -/
theorem schurConductor_eq_dual_schurProduct_dual (C D : Submodule F (ι → F)) :
    schurConductor C D = (schurProduct C D.euclideanDual).euclideanDual := by
  rw [← schurConductor_euclideanDual, euclideanDual_euclideanDual]

/-- Over a field and finite coordinate set, `(schurConductor C D).euclideanDual` equals
`schurProduct C D.euclideanDual`. -/
theorem euclideanDual_schurConductor (C D : Submodule F (ι → F)) :
    (schurConductor C D).euclideanDual = schurProduct C D.euclideanDual := by
  rw [schurConductor_eq_dual_schurProduct_dual, euclideanDual_euclideanDual]

theorem schurProduct_le_singleParityCheckCode_iff (C D : Submodule R (ι → R)) :
    schurProduct C D ≤ TauCeti.singleParityCheckCode R ι ↔ C ≤ D.euclideanDual := by
  rw [← TauCeti.euclideanDual_repetitionCode, schurProduct_le_iff_le_schurConductor,
    schurConductor_euclideanDual, schurProduct_repetitionCode_right]

/-- `schurSquare C` lies in the single-parity-check code iff `C` is self-orthogonal. -/
theorem schurSquare_le_singleParityCheckCode_iff (C : Submodule R (ι → R)) :
    schurSquare C ≤ TauCeti.singleParityCheckCode R ι ↔ C.IsSelfOrthogonal := by
  rw [schurSquare_def, schurProduct_le_singleParityCheckCode_iff, isSelfOrthogonal_iff_le]

theorem one_mem_euclideanDual_schurSquare_iff (C : Submodule R (ι → R)) :
    (1 : ι → R) ∈ (schurSquare C).euclideanDual ↔ C.IsSelfOrthogonal := by
  rw [schurSquare_def, ← schurConductor_euclideanDual, one_mem_schurConductor_iff,
    isSelfOrthogonal_iff_le]

end Duality

/-! ### 3. Unit diagonal scaling and coordinate relabelling -/

section UnitDiagScaleAndRelabelling

variable {R ι κ : Type*} [CommSemiring R]

private lemma mem_unitDiagScale_iff_inv {C : Submodule R (ι → R)} {u : ι → Rˣ} {y : ι → R} :
    y ∈ C.unitDiagScale u ↔ (fun i ↦ ((u i)⁻¹ : Rˣ) * y i) ∈ C := by
  rw [mem_unitDiagScale]; constructor
  · rintro ⟨x, hx, rfl⟩; convert hx using 1; ext i; simp [← mul_assoc, ← Units.val_mul]
  · intro hy; exact ⟨_, hy, by ext i; simp [← mul_assoc, ← Units.val_mul]⟩

private lemma schurConductor_map_equiv_of_mul (f : (ι → R) ≃ₗ[R] (κ → R))
    (hf : ∀ x y : ι → R, f (x * y) = f x * f y) (C D : Submodule R (ι → R)) :
    schurConductor (C.map (f : (ι → R) →ₗ[R] (κ → R))) (D.map (f : (ι → R) →ₗ[R] (κ → R))) =
      (schurConductor C D).map (f : (ι → R) →ₗ[R] (κ → R)) := by
  ext y; rw [mem_schurConductor, mem_map_equiv, mem_schurConductor]
  have hmul (c : ι → R) : f (f.symm y * c) = y * f c := by rw [hf, f.apply_symm_apply]
  constructor
  · intro hy c hc; obtain ⟨d, hd, hfd⟩ := hy (f c) ⟨c, hc, rfl⟩
    rw [← hmul c] at hfd; exact (f.injective hfd) ▸ hd
  · rintro hy _ ⟨c, hc, rfl⟩; change y * f c ∈ _; rw [← hmul c]; exact ⟨_, hy c hc, rfl⟩

/-- Unit diagonal scaling of a Schur product acts on the left factor. -/
theorem unitDiagScale_schurProduct_left (C D : Submodule R (ι → R)) (u : ι → Rˣ) :
    (schurProduct C D).unitDiagScale u = schurProduct (C.unitDiagScale u) D := by
  refine le_antisymm ?_ (schurProduct_le_iff.mpr fun _ hc' d hd ↦ ?_)
  · rw [unitDiagScale_def, Submodule.map_le_iff_le_comap, schurProduct_le_iff]
    intro c hc d hd
    rw [mem_comap, show (TauCeti.monomialEquiv u (Equiv.refl ι) : (ι → R) →ₗ[R] (ι → R)) (c * d) =
      (TauCeti.monomialEquiv u (Equiv.refl ι) c) * d by
      ext i; simp [TauCeti.monomialEquiv_apply, mul_assoc]]
    exact mul_mem_schurProduct
      (mem_unitDiagScale.mpr ⟨c, hc, by ext i; simp [TauCeti.monomialEquiv_apply]⟩) hd
  · obtain ⟨c, hc, rfl⟩ := mem_unitDiagScale.mp hc'
    exact mem_unitDiagScale.mpr ⟨c * d, mul_mem_schurProduct hc hd,
      by ext i; simp [mul_assoc]⟩

theorem unitDiagScale_schurProduct_right (C D : Submodule R (ι → R)) (u : ι → Rˣ) :
    (schurProduct C D).unitDiagScale u = schurProduct C (D.unitDiagScale u) := by
  rw [schurProduct_comm, unitDiagScale_schurProduct_left, schurProduct_comm]

/-- Schur product of unit-diagonally scaled codes scales the Schur product by `u * v`. -/
theorem schurProduct_unitDiagScale (C D : Submodule R (ι → R)) (u v : ι → Rˣ) :
    schurProduct (C.unitDiagScale u) (D.unitDiagScale v) =
      (schurProduct C D).unitDiagScale (u * v) := by
  rw [← unitDiagScale_schurProduct_left, ← unitDiagScale_schurProduct_right,
    unitDiagScale_mul, mul_comm v u]

theorem schurSquare_unitDiagScale (C : Submodule R (ι → R)) (u : ι → Rˣ) :
    (C.unitDiagScale u).schurSquare = C.schurSquare.unitDiagScale (u * u) := by
  rw [schurSquare_def, schurSquare_def]; exact schurProduct_unitDiagScale C C u u

theorem schurConductor_unitDiagScale_right (C D : Submodule R (ι → R)) (u : ι → Rˣ) :
    schurConductor C (D.unitDiagScale u) = (schurConductor C D).unitDiagScale u := by
  ext y; rw [mem_schurConductor, mem_unitDiagScale_iff_inv, mem_schurConductor]
  refine forall₂_congr fun c _ ↦ ?_; rw [mem_unitDiagScale_iff_inv]
  rw [show (fun i ↦ ((u i)⁻¹ : Rˣ) * (y * c) i) =
    (fun i ↦ ((u i)⁻¹ : Rˣ) * y i) * c by ext i; simp [mul_assoc]]

theorem schurConductor_unitDiagScale_left (C D : Submodule R (ι → R)) (u : ι → Rˣ) :
    schurConductor (C.unitDiagScale u) D = (schurConductor C D).unitDiagScale u⁻¹ := by
  ext y; rw [mem_schurConductor, mem_unitDiagScale_iff_inv, mem_schurConductor]
  simp only [Pi.inv_apply, inv_inv]
  have hmul (c : ι → R) : (fun i ↦ (u i : R) * y i) * c = y * (fun i ↦ (u i : R) * c i) := by
    ext i; simp [mul_left_comm, mul_comm]
  exact ⟨fun hy c hc ↦ hmul c ▸ hy _ (mem_unitDiagScale.mpr ⟨c, hc, rfl⟩),
    fun hy c' hc' ↦ let ⟨c, hc, hce⟩ := mem_unitDiagScale.mp hc'; hce ▸ hmul c ▸ hy c hc⟩

/-- Scaling `schurConductor` by `u` and `u * v` scales the conductor by `v`. -/
theorem schurConductor_unitDiagScale_mul (C D : Submodule R (ι → R)) (u v : ι → Rˣ) :
    schurConductor (C.unitDiagScale u) (D.unitDiagScale (u * v)) =
      (schurConductor C D).unitDiagScale v := by
  rw [schurConductor_unitDiagScale_right, schurConductor_unitDiagScale_left, unitDiagScale_mul,
    inv_mul_cancel_left]

@[simp] theorem schurConductor_unitDiagScale (C D : Submodule R (ι → R)) (u : ι → Rˣ) :
    schurConductor (C.unitDiagScale u) (D.unitDiagScale u) = schurConductor C D := by
  simpa using schurConductor_unitDiagScale_mul C D u 1

/-- Coordinate relabelling along `e : ι ≃ κ` commutes with `schurProduct`. -/
theorem schurProduct_funCongrLeft (C D : Submodule R (ι → R)) (e : ι ≃ κ) :
    schurProduct (C.map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R)))
        (D.map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R))) =
      (schurProduct C D).map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R)) := by
  let φ : (ι → R) →ₐ[R] (κ → R) :=
    { toFun := LinearEquiv.funCongrLeft R R e.symm
      map_zero' := by ext j; simp
      map_add' := fun _ _ ↦ by ext j; simp
      map_one' := by ext j; simp
      map_mul' := fun _ _ ↦ by ext j; simp
      commutes' := fun _ ↦ by ext j; simp }
  rw [schurProduct_eq_mul]
  exact (Submodule.map_mul C D φ).symm

theorem schurSquare_funCongrLeft (C : Submodule R (ι → R)) (e : ι ≃ κ) :
    schurSquare (C.map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R))) =
      (schurSquare C).map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R)) := by
  rw [schurSquare_def, schurSquare_def]; exact schurProduct_funCongrLeft C C e

/-- Coordinate relabelling along `e : ι ≃ κ` commutes with `schurConductor`. -/
theorem schurConductor_funCongrLeft (C D : Submodule R (ι → R)) (e : ι ≃ κ) :
    schurConductor (C.map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R)))
        (D.map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R))) =
      (schurConductor C D).map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R)) :=
  schurConductor_map_equiv_of_mul (LinearEquiv.funCongrLeft R R e.symm)
    (fun _ _ ↦ by ext j; simp) C D

theorem schurProduct_map_monomialEquiv (C D : Submodule R (ι → R)) (u v : ι → Rˣ) (e : ι ≃ κ) :
    schurProduct (C.map (TauCeti.monomialEquiv u e : (ι → R) →ₗ[R] (κ → R)))
        (D.map (TauCeti.monomialEquiv v e : (ι → R) →ₗ[R] (κ → R))) =
      (schurProduct C D).map (TauCeti.monomialEquiv (u * v) e : (ι → R) →ₗ[R] (κ → R)) := by
  simp only [map_monomialEquiv_eq_map_funCongrLeft_unitDiagScale, schurProduct_funCongrLeft,
    schurProduct_unitDiagScale]

theorem schurConductor_map_monomialEquiv_mul (C D : Submodule R (ι → R))
    (u v : ι → Rˣ) (e : ι ≃ κ) :
    schurConductor (C.map (TauCeti.monomialEquiv u e : (ι → R) →ₗ[R] (κ → R)))
        (D.map (TauCeti.monomialEquiv (u * v) e : (ι → R) →ₗ[R] (κ → R))) =
      (schurConductor C D).map (TauCeti.monomialEquiv v e : (ι → R) →ₗ[R] (κ → R)) := by
  simp only [map_monomialEquiv_eq_map_funCongrLeft_unitDiagScale, schurConductor_funCongrLeft,
    schurConductor_unitDiagScale_mul]

theorem schurConductor_map_monomialEquiv (C D : Submodule R (ι → R)) (u : ι → Rˣ) (e : ι ≃ κ) :
    schurConductor (C.map (TauCeti.monomialEquiv u e : (ι → R) →ₗ[R] (κ → R)))
        (D.map (TauCeti.monomialEquiv u e : (ι → R) →ₗ[R] (κ → R))) =
      (schurConductor C D).map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R)) := by
  simpa using schurConductor_map_monomialEquiv_mul C D u 1 e

end UnitDiagScaleAndRelabelling

end Submodule

/-! ### 4. Compatibility with puncturing, shortening, and reindexing -/

namespace TauCeti.LinearCode

open Submodule

variable {F ι κ : Type*} [Field F]

/-- Puncturing commutes with the Schur product of linear codes. -/
theorem puncture_schurProduct (C D : LinearCode F ι) (s : Set ι) :
    TauCeti.puncture (schurProduct C D) s =
      schurProduct (TauCeti.puncture C s) (TauCeti.puncture D s) := by
  refine le_antisymm ?_ (schurProduct_le_iff.mpr fun _ hc' _ hd' ↦ ?_)
  · rw [TauCeti.puncture_def, Submodule.map_le_iff_le_comap, schurProduct_le_iff]
    exact fun c hc d hd ↦ mul_mem_schurProduct (TauCeti.mem_puncture.mpr ⟨c, hc, fun _ ↦ rfl⟩)
      (TauCeti.mem_puncture.mpr ⟨d, hd, fun _ ↦ rfl⟩)
  · obtain ⟨c, hc, hcc'⟩ := TauCeti.mem_puncture.mp hc'
    obtain ⟨d, hd, hdd'⟩ := TauCeti.mem_puncture.mp hd'
    exact TauCeti.mem_puncture.mpr ⟨c * d, mul_mem_schurProduct hc hd,
      fun j ↦ by simp [hcc' j, hdd' j]⟩

theorem puncture_schurSquare (C : LinearCode F ι) (s : Set ι) :
    TauCeti.puncture (schurSquare C) s = schurSquare (TauCeti.puncture C s) := by
  rw [schurSquare_def, schurSquare_def]; exact puncture_schurProduct C C s

/-- Single-coordinate puncturing commutes with the Schur product. -/
theorem punctureAt_schurProduct (C D : LinearCode F ι) (i : ι) :
    TauCeti.punctureAt (schurProduct C D) i =
      schurProduct (TauCeti.punctureAt C i) (TauCeti.punctureAt D i) := by
  simp only [TauCeti.punctureAt_def, puncture_schurProduct]

/-- Single-coordinate puncturing commutes with the Schur square. -/
theorem punctureAt_schurSquare (C : LinearCode F ι) (i : ι) :
    TauCeti.punctureAt (schurSquare C) i = schurSquare (TauCeti.punctureAt C i) := by
  rw [schurSquare_def, schurSquare_def]; exact punctureAt_schurProduct C C i

/-- Shortening `schurConductor C E` to `s` equals `schurConductor (puncture C s) (shorten E s)`. -/
theorem shorten_schurConductor (C E : LinearCode F ι) (s : Set ι) :
    TauCeti.shorten (schurConductor C E) s =
      schurConductor (TauCeti.puncture C s) (TauCeti.shorten E s) := by
  classical
  have hext (y u : s → F) (c : ι → F) (h : ∀ j : s, c j = u j) :
      Subtype.val.extend (y * u) 0 = Subtype.val.extend y 0 * c := by
    ext i; by_cases hi : i ∈ s
    · rw [Function.extend_val_apply hi, Pi.mul_apply, Pi.mul_apply,
        Function.extend_val_apply hi, h ⟨i, hi⟩]
    · simp [Function.extend_val_apply' hi]
  ext y; rw [TauCeti.mem_shorten_iff_extend_mem, mem_schurConductor, mem_schurConductor]
  refine ⟨fun hy c' hc' ↦ ?_, fun hy c hc ↦ ?_⟩
  · obtain ⟨c, hc, hcc'⟩ := TauCeti.mem_puncture.mp hc'
    rw [TauCeti.mem_shorten_iff_extend_mem, hext y c' c hcc']; exact hy c hc
  · have hmem := (TauCeti.mem_shorten_iff_extend_mem).mp
      (hy (fun j : s ↦ c j) (TauCeti.mem_puncture.mpr ⟨c, hc, fun _ ↦ rfl⟩))
    rwa [← hext y (fun j : s ↦ c j) c (fun _ ↦ rfl)]

theorem shortenAt_schurConductor (C E : LinearCode F ι) (i : ι) :
    TauCeti.shortenAt (schurConductor C E) i =
      schurConductor (TauCeti.punctureAt C i) (TauCeti.shortenAt E i) := by
  simp only [TauCeti.shortenAt_def, TauCeti.punctureAt_def, shorten_schurConductor]

theorem reindex_schurProduct (C D : LinearCode F ι) (e : κ ≃ ι) :
    TauCeti.reindex (schurProduct C D) e =
      schurProduct (TauCeti.reindex C e) (TauCeti.reindex D e) := by
  simpa only [TauCeti.reindex_def, Equiv.symm_symm] using
    (schurProduct_funCongrLeft C D e.symm).symm

theorem reindex_schurSquare (C : LinearCode F ι) (e : κ ≃ ι) :
    TauCeti.reindex (schurSquare C) e = schurSquare (TauCeti.reindex C e) := by
  rw [schurSquare_def, schurSquare_def]; exact reindex_schurProduct C C e

theorem reindex_schurConductor (C D : LinearCode F ι) (e : κ ≃ ι) :
    TauCeti.reindex (schurConductor C D) e =
      schurConductor (TauCeti.reindex C e) (TauCeti.reindex D e) := by
  simpa only [TauCeti.reindex_def, Equiv.symm_symm] using
    (schurConductor_funCongrLeft C D e.symm).symm

end TauCeti.LinearCode

/-! ### 5. Concrete finite-field witnesses -/

namespace Submodule

section Witnesses

private local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma finrank_span_of_range {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} {v : Fin n → V} {s : Set V} (hli : LinearIndependent F v) (hs : Set.range v = s) :
    Module.finrank F (Submodule.span F s) = n := hs ▸ by simpa using finrank_span_eq_card hli

private lemma finrank_euclideanDual_of_eq_three {F : Type*} [Field F]
    {C : Submodule F (Fin 4 → F)} (h : Module.finrank F C.schurSquare = 3) :
    Module.finrank F C.schurSquare.euclideanDual = 1 := by
  have h' := Submodule.finrank_add_finrank_euclideanDual C.schurSquare
  rw [h, Fintype.card_fin] at h'; omega

private lemma schurSquare_span_pair {R ι : Type*} [CommSemiring R] (a b : ι → R) :
    (Submodule.span R {a, b}).schurSquare = Submodule.span R {a * a, a * b, b * b} := by
  rw [schurSquare_span]; refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨c, hc, d, hd, rfl⟩; rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    exacts [Submodule.subset_span (by simp), Submodule.subset_span (by simp),
      Submodule.subset_span (Or.inr (Or.inl (mul_comm _ _))), Submodule.subset_span (by simp)]
  · rintro x (rfl | rfl | rfl) <;> exact Submodule.subset_span ⟨_, by simp, _, by simp, rfl⟩

/-- Over `ZMod 5` on `Fin 4`, the `[4, 2]` evaluation code spanned by `(1, 1, 1, 1)` and
`(0, 1, 2, 3)` has `3`-dimensional Schur square, `1`-dimensional self-conductor equal to the
repetition code, scaling-invariant conductor off `1 ∈ C`, and `1`-dimensional dual Schur square. -/
theorem exists_schurSquare_and_schurConductor_zmod_five :
    ∃ (C : Submodule (ZMod 5) (Fin 4 → ZMod 5)) (u : Fin 4 → (ZMod 5)ˣ),
      Module.finrank (ZMod 5) C = 2 ∧ Module.finrank (ZMod 5) C.schurSquare = 3 ∧
      schurConductor C C = TauCeti.repetitionCode (ZMod 5) (Fin 4) ∧
      Module.finrank (ZMod 5) (schurConductor C C) = 1 ∧
      (1 : Fin 4 → ZMod 5) ∉ C.unitDiagScale u ∧
      schurConductor (C.unitDiagScale u) (C.unitDiagScale u) = schurConductor C C ∧
      Module.finrank (ZMod 5) (C.unitDiagScale u).schurSquare = 3 ∧
      schurConductor C C.euclideanDual = C.schurSquare.euclideanDual ∧
      Module.finrank (ZMod 5) C.schurSquare.euclideanDual = 1 := by
  let v₀ : Fin 4 → ZMod 5 := 1; let v₁ : Fin 4 → ZMod 5 := ![0, 1, 2, 3]
  let v₂ : Fin 4 → ZMod 5 := ![0, 1, 4, 4]
  let C : Submodule (ZMod 5) (Fin 4 → ZMod 5) := Submodule.span (ZMod 5) {v₀, v₁}
  let u : Fin 4 → (ZMod 5)ˣ := fun i ↦ Units.mk0 (![1, 2, 3, 4] i) (by fin_cases i <;> decide)
  have hli3 : LinearIndependent (ZMod 5) ![v₀, v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have h0 : g 0 = 0 := by simpa [Fin.sum_univ_three, v₀, v₁, v₂] using congrFun hg 0
    have h1 : g 1 + g 2 = 0 := by simpa [Fin.sum_univ_three, v₀, v₁, v₂, h0] using congrFun hg 1
    have h2 : g 1 * 2 + g 2 * 4 = 0 := by
      simpa [Fin.sum_univ_three, v₀, v₁, v₂, h0] using congrFun hg 2
    have hg1 : g 1 = 0 := (mul_eq_zero.mp (show (-2 : ZMod 5) * g 1 = 0 by
      calc (-2 : ZMod 5) * g 1 = (g 1 * 2 + g 2 * 4) - 4 * (g 1 + g 2) := by ring
        _ = 0 := by rw [h2, h1]; ring)).resolve_left (by decide)
    have hg2 : g 2 = 0 := by simpa [hg1] using h1
    intro k; fin_cases k <;> assumption
  have hli2 : LinearIndependent (ZMod 5) ![v₀, v₁] := by
    convert hli3.comp ![0, 1] (by decide); ext i; fin_cases i <;> rfl
  have hsq_eq : C.schurSquare = Submodule.span (ZMod 5) {v₀, v₁, v₂} := by
    rw [show C = Submodule.span (ZMod 5) {v₀, v₁} from rfl, schurSquare_span_pair,
      show v₀ * v₀ = v₀ by ext i; fin_cases i <;> decide,
      show v₀ * v₁ = v₁ by ext i; fin_cases i <;> decide,
      show v₁ * v₁ = v₂ by ext i; fin_cases i <;> decide]
  have hsq_dim : Module.finrank (ZMod 5) C.schurSquare = 3 :=
    hsq_eq ▸ finrank_span_of_range hli3 (by ext x; simp; tauto)
  have hcond_eq : schurConductor C C = TauCeti.repetitionCode (ZMod 5) (Fin 4) := by
    refine le_antisymm (fun z hz ↦ ?_)
      (schurProduct_le_iff_le_schurConductor.mp (schurProduct_repetitionCode_left C).le)
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp
      (hz v₀ (Submodule.subset_span (Set.mem_insert _ _)))
    obtain ⟨a', b', hab'⟩ := Submodule.mem_span_pair.mp
      (hz v₁ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    have h1 : a + b = z 1 := by simpa [v₀, v₁] using congrFun hab 1
    have h2 : a + 2 * b = z 2 := by simpa [v₀, v₁, mul_comm] using congrFun hab 2
    have k0 : a' = 0 := by simpa [v₀, v₁] using congrFun hab' 0
    have k1 : b' = z 1 := by simpa [v₀, v₁, k0] using congrFun hab' 1
    have k2 : 2 * b' = 2 * z 2 := by simpa [v₀, v₁, k0, mul_comm] using congrFun hab' 2
    have hb0 : b = 0 := (mul_eq_zero.mp (show (2 : ZMod 5) * b = 0 by
      calc (2 : ZMod 5) * b = 2 * (a + 2 * b) - 2 * (a + b) := by ring
        _ = 0 := by rw [h2, h1, ← k2, ← k1]; ring)).resolve_left (by decide)
    exact (TauCeti.mem_repetitionCode (ZMod 5) (Fin 4)).mpr
      ⟨a, by ext i; simpa [hb0, v₀] using congrFun hab i⟩
  have h1_notMem : (1 : Fin 4 → ZMod 5) ∉ C.unitDiagScale u := by
    intro h1; rw [mem_unitDiagScale] at h1; obtain ⟨c, hc, hce⟩ := h1
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hc
    have h0 : a = 1 := by simpa [v₀, v₁, u] using congrFun hce 0
    have h1' : 2 * (a + b) = 1 := by simpa [v₀, v₁, u] using congrFun hce 1
    have h2 : 3 * (a + 2 * b) = 1 := by simpa [v₀, v₁, u, mul_comm] using congrFun hce 2
    have hbad : (0 : ZMod 5) = -1 := by
      calc (0 : ZMod 5) = 3 * (2 * (a + b)) - 3 * (a + 2 * b) - 3 * a := by ring
        _ = -1 := by rw [h1', h2, h0]; ring
    revert hbad; decide
  exact ⟨C, u, finrank_span_of_range hli2 (by ext x; simp; tauto), hsq_dim, hcond_eq,
    by rw [hcond_eq, TauCeti.finrank_repetitionCode], h1_notMem, schurConductor_unitDiagScale C C u,
    by rw [schurSquare_unitDiagScale, finrank_unitDiagScale, hsq_dim],
    (schurConductor_euclideanDual C C).trans (by rw [← schurSquare_def]),
    finrank_euclideanDual_of_eq_three hsq_dim⟩

/-- Over `ZMod 2` on `Fin 4`, the `[4, 2, 2]_2` code spanned by `(1, 1, 1, 0)` and `(0, 1, 1, 1)`
has `3`-dimensional Schur square, Schur self-conductor equal to the repetition code (not in `C`),
and `1`-dimensional dual Schur square matching `schurConductor C C.euclideanDual`. -/
theorem exists_schurSquare_and_schurConductor_zmod_two :
    ∃ C : Submodule (ZMod 2) (Fin 4 → ZMod 2),
      Module.finrank (ZMod 2) C = 2 ∧ Module.finrank (ZMod 2) C.schurSquare = 3 ∧
      schurConductor C C = TauCeti.repetitionCode (ZMod 2) (Fin 4) ∧
      ¬ TauCeti.repetitionCode (ZMod 2) (Fin 4) ≤ C ∧
      schurConductor C C.euclideanDual = C.schurSquare.euclideanDual ∧
      Module.finrank (ZMod 2) C.schurSquare.euclideanDual = 1 := by
  let b₀ : Fin 4 → ZMod 2 := ![1, 1, 1, 0]; let b₁ : Fin 4 → ZMod 2 := ![0, 1, 1, 1]
  let b₂ : Fin 4 → ZMod 2 := ![0, 1, 1, 0]
  let C : Submodule (ZMod 2) (Fin 4 → ZMod 2) := Submodule.span (ZMod 2) {b₀, b₁}
  have hli3 : LinearIndependent (ZMod 2) ![b₀, b₁, b₂] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hg0 : g 0 = 0 := by simpa [Fin.sum_univ_three, b₀, b₁, b₂] using congrFun hg 0
    have hg1 : g 1 = 0 := by simpa [Fin.sum_univ_three, b₀, b₁, b₂] using congrFun hg 3
    have hg2 : g 2 = 0 := by simpa [Fin.sum_univ_three, b₀, b₁, b₂, hg0, hg1] using congrFun hg 1
    intro k; fin_cases k <;> assumption
  have hli2 : LinearIndependent (ZMod 2) ![b₀, b₁] := by
    convert hli3.comp ![0, 1] (by decide); ext i; fin_cases i <;> rfl
  have hsq_eq : C.schurSquare = Submodule.span (ZMod 2) {b₀, b₁, b₂} := by
    rw [show C = Submodule.span (ZMod 2) {b₀, b₁} from rfl, schurSquare_span_pair,
      show b₀ * b₀ = b₀ by ext i; fin_cases i <;> decide,
      show b₀ * b₁ = b₂ by ext i; fin_cases i <;> decide,
      show b₁ * b₁ = b₁ by ext i; fin_cases i <;> decide,
      show ({b₀, b₂, b₁} : Set (Fin 4 → ZMod 2)) = {b₀, b₁, b₂} by ext x; simp; tauto]
  have hsq_dim : Module.finrank (ZMod 2) C.schurSquare = 3 :=
    hsq_eq ▸ finrank_span_of_range hli3 (by ext x; simp; tauto)
  have hcond_eq : schurConductor C C = TauCeti.repetitionCode (ZMod 2) (Fin 4) := by
    refine le_antisymm (fun z hz ↦ ?_)
      (schurProduct_le_iff_le_schurConductor.mp (schurProduct_repetitionCode_left C).le)
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp
      (hz b₀ (Submodule.subset_span (Set.mem_insert _ _)))
    obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.mp
      (hz b₁ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    have hb : b = 0 := by simpa [b₀, b₁] using congrFun hab 3
    have hc0 : c = 0 := by simpa [b₀, b₁] using congrFun hcd 0
    have hz0 : z 0 = a := by simpa [b₀, b₁] using (congrFun hab 0).symm
    have hz1 : z 1 = a := by simpa [b₀, b₁, hb] using (congrFun hab 1).symm
    have hz2 : z 2 = a := by simpa [b₀, b₁, hb] using (congrFun hab 2).symm
    have k2 : d = z 2 := by simpa [b₀, b₁, hc0] using congrFun hcd 2
    have k3 : z 3 = d := by simpa [b₀, b₁, hc0] using (congrFun hcd 3).symm
    exact (TauCeti.mem_repetitionCode (ZMod 2) (Fin 4)).mpr
      ⟨a, by ext i; fin_cases i <;> simp [hz0, hz1, hz2, k3.trans (k2.trans hz2)]⟩
  have hnot_le : ¬ TauCeti.repetitionCode (ZMod 2) (Fin 4) ≤ C := by
    intro hle; obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp
      (hle ((TauCeti.mem_repetitionCode (ZMod 2) (Fin 4)).mpr ⟨1, rfl⟩))
    have ha1 : a = 1 := by simpa [b₀, b₁] using congrFun hab 0
    have hb1 : b = 1 := by simpa [b₀, b₁] using congrFun hab 3
    have hbad : (1 : ZMod 2) + 1 = 1 := by simpa [b₀, b₁, ha1, hb1] using congrFun hab 1
    revert hbad; decide
  exact ⟨C, finrank_span_of_range hli2 (by ext x; simp; tauto), hsq_dim, hcond_eq, hnot_le,
    (schurConductor_euclideanDual C C).trans (by rw [← schurSquare_def]),
    finrank_euclideanDual_of_eq_three hsq_dim⟩

/-- Over `ZMod 2` on `Fin 4`, the `[4, 2, 2]_2` self-dual code spanned by `(1, 1, 0, 0)` and
`(0, 0, 1, 1)` is Schur-idempotent (`C.schurSquare = C`) and satisfies `schurConductor C C = C`. -/
theorem exists_schurSquare_eq_self_zmod_two :
    ∃ C : Submodule (ZMod 2) (Fin 4 → ZMod 2),
      Module.finrank (ZMod 2) C = 2 ∧ C.IsSelfDual ∧ C.schurSquare = C ∧
      schurConductor C C = C := by
  let e₀ : Fin 4 → ZMod 2 := ![1, 1, 0, 0]; let e₁ : Fin 4 → ZMod 2 := ![0, 0, 1, 1]
  let C : Submodule (ZMod 2) (Fin 4 → ZMod 2) := Submodule.span (ZMod 2) {e₀, e₁}
  have hli2 : LinearIndependent (ZMod 2) ![e₀, e₁] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hg0 : g 0 = 0 := by simpa [Fin.sum_univ_two, e₀, e₁] using congrFun hg 0
    have hg1 : g 1 = 0 := by simpa [Fin.sum_univ_two, e₀, e₁] using congrFun hg 2
    intro k; fin_cases k <;> assumption
  have hC_dim : Module.finrank (ZMod 2) C = 2 := finrank_span_of_range hli2 (by ext x; simp; tauto)
  have h1C : (1 : Fin 4 → ZMod 2) ∈ C := by
    rw [← show e₀ + e₁ = 1 by ext i; fin_cases i <;> decide]
    exact C.add_mem (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hsq : C.schurSquare = C := by
    refine le_antisymm ?_ (le_schurSquare_of_one_mem h1C)
    rw [show C = Submodule.span (ZMod 2) {e₀, e₁} from rfl, schurSquare_span_pair,
      show e₀ * e₀ = e₀ by ext i; fin_cases i <;> decide,
      show e₀ * e₁ = 0 by ext i; fin_cases i <;> decide,
      show e₁ * e₁ = e₁ by ext i; fin_cases i <;> decide, Submodule.span_le]
    rintro x (rfl | rfl | rfl)
    exacts [Submodule.subset_span (Set.mem_insert _ _), C.zero_mem,
      Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))]
  have hSO : C.IsSelfOrthogonal := by
    rw [← schurSquare_le_singleParityCheckCode_iff, hsq,
      show C = Submodule.span (ZMod 2) {e₀, e₁} from rfl, Submodule.span_le]
    rintro x (rfl | rfl) <;> rw [SetLike.mem_coe, TauCeti.mem_singleParityCheckCode] <;> decide
  exact ⟨C, hC_dim, hSO.isSelfDual_of_card_le_two_mul_finrank (by rw [hC_dim, Fintype.card_fin]),
    hsq, le_antisymm (fun z hz ↦ by simpa using hz 1 h1C)
      (schurProduct_le_iff_le_schurConductor.mp (by rw [← schurSquare_def]; exact hsq.le))⟩

end Witnesses

end Submodule
